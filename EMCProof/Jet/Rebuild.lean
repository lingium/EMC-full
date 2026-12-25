module

public import EMCProof.Jet.Prepared
public meta import EMCProof.Jet.Prepared

public meta section

/-! A search for repetitions in the symbolic matrix entries. Source and result
are both submitted to the kernel after expansion of each proposed pattern. -/
open Lean Elab Command Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet.Rebuild
open Alphabet

structure Pattern where
  dict : Std.HashMap Expr Nat := {}
  items : Array Expr := #[]
  seen : Std.HashMap Expr (Nat × Expr) := {}

partial def tree (x : Expr) : StateM Pattern (Nat × Expr) := do
  if let some u := (← get).seen[x]? then return u
  let e ← if x.isAppOf ``Term.add then do
    let a := x.getAppArgs
    let (k,t) ← tree a[1]!
    let (j,u) ← tree a[2]!
    pure (k+j,mkApp2 (mkConst ``Tree.pair) t u)
  else do
    let s ← get
    let i := s.items.size
    set {s with items := s.items.push x, dict := s.dict.insert x i}
    pure (1,mkApp (mkConst ``Tree.item) (mkRawNatLit i))
  modify fun s => {s with seen := s.seen.insert x e}
  return e

def plus := mkApp2 (Graph.token ``Term.add)
def many (x : Expr) : Nat → Nat → Expr
  | 0,_ => Graph.zero
  | k+1,n =>
    if n == 0 then Graph.zero else if n == 1 then x else
    let l := many x k (n/2)
    if n%2 == 0 then plus l l else plus x (plus l l)

structure Visit where
  cert : Expr
  typed : Expr
  deriving Inhabited

def original (x : Expr) : Visit := ⟨mkApp (mkConst ``Pair.leaf) x,x⟩

abbrev Cache := Std.HashMap Expr Visit

partial def collect (x : Expr) : StateM Cache Visit := do
  if let some v := (← get)[x]? then return v
  let op := x.getAppFn.constName?.getD Name.anonymous
  let args := x.getAppArgs
  let mut pair := original x
  let mut acted := false
  if op == ``Term.add then
    let ((count,t),s) := (tree x).run {}
    if count ≥ 15 && 2*s.items.size ≤ count && count < 65536 then
      let mut visits := #[]
      for y in s.items do
        visits := visits.push (← collect y)
      let ty := mkConst ``Pair
      let height := s.items.size.log2+1
      let a := Fast.balanced ty (original Graph.zero).cert (visits.map Visit.cert) height
      let lookup := mkApp2 (mkConst ``Point.Vec.get) ty a
      let v := mkApp3 (mkConst ``Pair.block) lookup t (mkRawNatLit s.items.size)
      let mut freq := Array.replicate s.items.size 0
      let mut stack := [x]
      while !stack.isEmpty do
        let y := stack.head!
        stack := stack.tail!
        if let some i := s.dict[y]? then
          freq := freq.modify i (· + 1)
        else
          let r := y.getAppArgs
          stack := r[1]!::r[2]!::stack
      let mut body := Graph.zero
      for (item,i) in visits.zipIdx do
        let r := many item.typed 16 freq[i]!
        body := if i == 0 then r else plus r body
      pair := ⟨v,body⟩
      acted := true
  if !acted then
    if [``Term.add,``Term.mul,``Term.div,``Term.sub].contains op then
      let a ← collect args[1]!
      let b ← collect args[2]!
      if a.typed != args[1]! || b.typed != args[2]! then
        let f := if op == ``Term.add then ``Pair.add else if op == ``Term.mul then ``Pair.mul
                 else if op == ``Term.div then ``Pair.div else ``Pair.sub
        pair := ⟨mkApp2 (mkConst f) a.cert b.cert,mkApp2 (Graph.token op) a.typed b.typed⟩
    else if op == ``Term.neg || op == ``Term.pow then
      let a ← collect args[1]!
      if a.typed != args[1]! then
        if op == ``Term.neg then
          pair := ⟨mkApp (mkConst ``Pair.neg) a.cert,Graph.neg a.typed⟩
        else
          pair := ⟨mkApp2 (mkConst ``Pair.pow) a.cert args[2]!,Graph.pow a.typed args[2]!⟩
  modify fun m => m.insert x pair
  return pair

def shrink (xs : Collect.Rows) : StateM Cache (Collect.Rows × Expr) := do
  let slot := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) (mkConst ``Pair)
  let put := mkApp2 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Pair)
  let mut table := #[]
  let mut rows := #[]
  for (word,cell) in xs do
    let mut cert := #[]
    let mut ys := #[]
    for (i,x) in cell do
      let v ← collect x
      cert := cert.push (mkApp2 put (mkRawNatLit i) v.cert)
      ys := ys.push (i,v.typed)
    table := table.push (Collect.list slot cert.toList)
    rows := rows.push (word,ys.toList)
  return (rows.toList,Collect.list (mkApp (mkConst ``List [.zero]) slot) table.toList)
end EMCProof.Jet.Rebuild

namespace EMCProof.Jet.Reify
elab "collectJet " constant:ident table:ident z:num lo:num len:num : command => do
  let some region := Point.zones[z.getNat]? | throwError "bad region"
  let data ← Fuse.collectData (marked region)
  let xs := (data.drop lo.getNat).take len.getNat
  let prices := ((feesAt region).drop lo.getNat).take len.getNat
  unless xs.length == prices.length do throwError "uncovered charges"
  let (ys,_) := (Graph.changeRows xs).run {}
  let ((zs,cert),_) := (Rebuild.shrink ys).run {}
  let (body,_) := (calculate zs prices).run {}
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl {
    name := (← getCurrNamespace) ++ table.getId
    levelParams := [], type := mkConst ``Alphabet.Table, value := cert
    hints := .regular 1, safety := .safe }
  let fn (a : Name) := mkForall .anonymous .default (mkConst a) (mkConst ``Box)
  let e := mkLambda `a .default (mkConst ``Tier) <| mkLambda `d .default (mkConst ``Degree) <| mkLambda `u .default (fn ``Normal.Atom) <|
           mkLambda `v .default (fn ``Scalar) <| mkLambda `p .default
            (mkApp (mkConst ``Factors) (mkConst ``Box)) body
  let nm := (← getCurrNamespace) ++ constant.getId
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl {
    name := nm, levelParams := [], type := mkConst ``Engine, value := e
    hints := .regular 1
    safety := .safe
  }
end EMCProof.Jet.Reify
