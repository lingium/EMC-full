module

public import EMCProof.Jet.Rewriter
public meta import EMCProof.Jet.Rewriter
public import EMCProof.Jet.Tariff
public meta import EMCProof.Jet.Tariff
public import EMCProof.Jet.Signed
public meta import EMCProof.Jet.Signed

@[expose] public section

/-!
Compilation of the fixed polynomial checks to ordinary natural-number terms.
The equality asserted after each use of compileJet must hold by kernel reduction.
-/
open Lean Elab Command
open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
open Erdos1020.Slice.Traces.Moments.Code

namespace EMCProof.Jet
abbrev Engine := Tier → Degree → (Normal.Atom → Box) → (Scalar → Box) → Factors Box → Box.Cost

abbrev Rates := Tier → List Sparse.Receipt

def Exact (a : Rates) (l : Sparse.Columns) (m : Engine) : Prop :=
  ∀ c d u v p, m c d u v p = Offset.account d u v p (a c) l

def together (k g : Engine) : Engine := fun c d u v p => (k c d u v p).plus (g c d u v p)

theorem merge {l₁ l₂ : List Sparse.Receipt} {cs₁ cs₂ : Sparse.Columns}
    (h : l₁.length = cs₁.length) (d : Degree) (u : Normal.Atom → Box)
    (v : Scalar → Box) (p : Factors Box) :
    Offset.account d u v p (l₁++l₂) (cs₁++cs₂) =
    (Offset.account d u v p l₁ cs₁).plus (Offset.account d u v p l₂ cs₂) := by
  induction l₁ generalizing cs₁ with
  | nil =>
    have he : cs₁ = [] := List.length_eq_zero_iff.mp h.symm
    subst cs₁
    simp [Offset.account,Box.Cost.plus]
  | cons x t ih =>
    cases cs₁ with
    | nil => simp at h
    | cons y r =>
      obtain ⟨w,b⟩ := x
      obtain ⟨o,f⟩ := y
      have m := Nat.succ.inj h
      rw [List.cons_append,List.cons_append,Offset.account,Offset.account,ih m]
      simp only [Box.Cost.plus,Nat.add_assoc]

theorem glue {l₀ l₁ l₂ : Rates} {cs₀ cs₁ cs₂ : Sparse.Columns}
    {g h : Engine} (left : Exact l₁ cs₁ g) (right : Exact l₂ cs₂ h)
    (hl : ∀ c, l₀ c = l₁ c ++ l₂ c) (hc : cs₀ = cs₁ ++ cs₂)
    (length : ∀ c, (l₁ c).length = cs₁.length) : Exact l₀ cs₀ (together g h) := by
  intro c d u v p
  rw [together,left,right,hl c,hc,merge (length c)]
end EMCProof.Jet

meta section
namespace EMCProof.Jet.Reify
open EMCProof.Fuse

def combine (a b : Fields) : Fields :=
  ⟨a.crossP b.p b.n, a.crossN b.p b.n, Fuse.mul a.m b.m, add a.b b.b⟩

def truncate (d : Expr) (a : Fields) : Fields :=
  let floor := mkApp (mkConst ``Jet.down) d
  ⟨mkApp floor a.p,mkApp floor a.n,add (div a.m (mkConst ``S)) one,
    add a.b (div a.m (mkConst ``B))⟩

def minus := mkApp2 (mkConst ``Nat.sub)

def shifted (q : Expr) (x : Fields) : Expr :=
  minus (add x.p q) x.n
def weightFast (d p : Expr) (s : Fast.Slot) : Fields := Id.run do
  let l := mkRawNatLit s.left
  let f := mkProj ``Factors 0 p
  let r := mkProj ``Factors 1 p
  let R := mkApp (mkConst ``Offset.R) d
  let W := mkApp (mkConst ``Offset.W) d
  if s.dim == 0 then
    let a := fields (mkApp f l)
    return ⟨shifted W a,a.m,a.m,a.b⟩
  let right := mkRawNatLit s.right
  let m := mkRawNatLit s.mult
  let fin (i : Nat) (a : Fields) : Fields :=
    let v := add a.p (Fuse.mul (mkRawNatLit i) (Fuse.mul R R))
    let v := minus (add W (Fuse.mul m v)) (Fuse.mul (Fuse.mul m R) a.n)
    ⟨v,Fuse.mul m a.m,Fuse.mul m a.m,a.b⟩
  let mut a := Fields.zeroes
  let mut cuts := #[]
  for k in [:s.dim] do
    if k == 2 || k == 5 || k == 8 || k == 12 || k == 16 then
      cuts := cuts.push (mkApp2 (mkProj ``Factors 2 p) l (mkRawNatLit k),(fin k a).box)
    let x := fields (mkApp2 r l (mkRawNatLit k))
    let y := fields (mkApp2 r right (mkRawNatLit k))
    let u := shifted R x
    let v := shifted R y
    a := ⟨add a.p (Fuse.mul u v), add a.n (add u v),
          add a.m (Fuse.mul x.m y.m), add a.b (add x.b y.b)⟩
  a := fin s.dim a
  for (c,w) in cuts.reverse do
    a := fields (mkApp3 (mkConst ``choosePrefix) c w a.box)
  return ⟨a.p,a.m,a.m,a.b⟩

def payout (d : Expr) (x y : Fields) : Fields :=
  let W := mkApp (mkConst ``Offset.W) d
  let z := shifted W y
  ⟨Fuse.mul x.p z,add x.p z,Fuse.mul x.m y.m,
    add x.b (add y.b (add (div y.m (mkConst ``H)) (div x.m (mkConst ``H))))⟩

partial def calcNode (d u v x : Expr) : StateM Mem Fields := do
  if let some p := (← get)[x]? then return p
  let name := (x.getAppFn.constName?.getD Name.anonymous).getString!
  let a := x.getAppArgs
  let p ← match name with
    | "atom" => pure (fields (mkApp u a[1]!))
    | "arg" => pure (fields (mkApp v a[1]!))
    | "zero" => pure (lit (mkConst ``S) zero)
    | "one" => pure (lit (mkConst ``S) one)
    | "nat" => pure (lit (mkConst ``S) a[1]!)
    | "neg" => do pure ((← calcNode d u v a[1]!).flip)
    | "add" => do pure ((← calcNode d u v a[1]!).sum (← calcNode d u v a[2]!))
    | "sub" => do pure ((← calcNode d u v a[1]!).sum (← calcNode d u v a[2]!).flip)
    | "mul" => do
      let q ← calcNode d u v a[1]!
      let r ← calcNode d u v a[2]!
      pure (truncate d (combine q r))
    | "div" => do
      let q ← calcNode d u v a[1]!
      let r ← calcNode d u v a[2]!
      let s := fields (mkApp2 (mkConst ``Jet.inv) d r.box)
      pure (truncate d (combine q s))
    | "pow" => do pure (fields (mkApp3 (mkConst ``Jet.power) d (← calcNode d u v a[1]!).box a[2]!))
    | _ => panic! "unexpected transformed operation"
  modify fun s => s.insert x p
  return p

def calculate (l : Collect.Rows) (prices : List LinePrices) : StateM Mem Expr := do
  let d := mkBVar 3
  let u := mkBVar 2
  let v := mkBVar 1
  let p := mkBVar 0
  let w := Fast.slotList.toArray.map (weightFast d p)
  let mut top := Fuse.zero
  let mut credit := Fuse.zero
  let mut bad := Fuse.zero
  for ((_,ts),(word,q),i₁,i₂,i₃,i₄,i₅) in (l.zip prices).reverse do
    let mut a := Fields.zeroes
    let mut totalSize := Fuse.zero
    for (i,r) in ts.reverse do
      let b ← calcNode d u v r
      a := (payout d w[i]! b).sum a
      let mass := mkApp (mkConst ``Jet.total) (add b.p b.n)
      totalSize := add (Fuse.mul w[i]!.m mass) totalSize
    let fee := mkApp7 (mkConst ``price) (mkBVar 4) (mkRawNatLit q) (mkRawNatLit i₁) (mkRawNatLit i₂)
      (mkRawNatLit i₃) (mkRawNatLit i₄) (mkRawNatLit i₅)
    let c := mkApp6 (mkConst ``Offset.credit) d (toExpr word.isEmpty) (mkRawNatLit ts.length) a.p a.n totalSize
    if word.isEmpty then
      top := add a.m top
      credit := add c credit
    else
      top := add (Fuse.mul fee a.m) top
      credit := add (Fuse.mul fee c) credit
    bad := add (add a.b (div a.m (mkConst ``H))) bad
  return mkApp3 (mkConst ``Box.Cost.mk) top credit bad

elab "compileJet " constant:ident z:num lo:num len:num : command => do
  let some region := Point.zones[z.getNat]? | throwError "bad region"
  let data ← Fuse.collectData (marked region)
  let xs := (data.drop lo.getNat).take len.getNat
  let prices := ((feesAt region).drop lo.getNat).take len.getNat
  unless xs.length == prices.length do throwError "uncovered charges"
  let (ys,_) := (Graph.changeRows xs).run {}
  let (body,_) := (calculate ys prices).run {}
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
