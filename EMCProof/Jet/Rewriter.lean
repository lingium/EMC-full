module

public import EMCProof.Jet.Account
public meta import EMCProof.Jet.Account

public meta section

/-!
Shared representation of the reciprocal-coordinate change for use by the
elaborator. A candidate divided difference is allowed here. The definition
in Normal.finish is the one that checks the leading polynomial vanishes.
-/
open Lean Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet.Graph
deriving instance ToExpr for Normal.Atom

def keys : List Wire.Key :=
  [.m,.r,.N,.b,.B,.bt,.Bt,.rho,.fac,.lo,.hi,.D,.E,.Dm,.Fm,.dk,.fk,.dm,.fm,
   .newUpper,.newLower,.T1,.eStar,.eLo,.eHi,.vLo,.vHi,.Cu,.Ju,.Vmax,.baseRate,.highRate,
   .piMin,.awayMin,.amplitude]
def scalarTable : Std.HashMap Expr Scalar := Id.run do
  let mut t := {}
  for k in keys do
    let i := Scalar.name k
    t := t.insert (toExpr i) i
  for j in [Site.here,.prev,.two] do
    let i := Scalar.rank j
    t := t.insert (toExpr i) i
    for q in [Wire.Pop.all,.off,.tail] do
      for n in [:9] do
        let i := Scalar.prob q j n
        t := t.insert (toExpr i) i
  return t

def token (s : Name) := mkApp (mkConst s) (mkConst ``Normal.Atom)
def add := mkApp2 (token ``Term.add)
def mul := mkApp2 (token ``Term.mul)
def sub := mkApp2 (token ``Term.sub)
def div := mkApp2 (token ``Term.div)
def neg := mkApp (token ``Term.neg)
def pow := mkApp2 (token ``Term.pow)
def atom (i : Normal.Atom) := mkApp (token ``Term.atom) (toExpr i)
def one := token ``Term.one
def zero := token ``Term.zero

def quote : Normal.Form → Expr
  | .one => one
  | .zero => zero
  | .nat i => mkApp (token ``Term.nat) (mkRawNatLit i)
  | .atom i => atom i
  | .arg i => mkApp (token ``Term.arg) (toExpr i)
  | .add x y => add (quote x) (quote y)
  | .neg x => neg (quote x)
  | .sub x y => sub (quote x) (quote y)
  | .mul x y => mul (quote x) (quote y)
  | .div x y => div (quote x) (quote y)
  | .pow x i => pow (quote x) (mkRawNatLit i)

structure A where
  body : Expr
  head : Expr
  slope : Expr
  deriving Inhabited

namespace A
def fixed (a : Expr) : A := ⟨a,a,zero⟩
def arg (s : Scalar) : A :=
  let u := Normal.factor s
  ⟨quote (.arg s),quote u.lead,quote u.rest⟩
def sum (a b : A) : A :=
  ⟨add a.body b.body,add a.head b.head,add a.slope b.slope⟩
def flip (a : A) : A := ⟨neg a.body,neg a.head,neg a.slope⟩
def times (a b : A) : A :=
  ⟨mul a.body b.body,mul a.head b.head,add (mul a.slope b.body) (mul a.head b.slope)⟩
def fraction (a b : A) : A :=
  ⟨div a.body b.body,div a.head b.head,
   div (sub (mul a.slope b.head) (mul a.head b.slope)) (mul b.body b.head)⟩
def byY (a : A) (k : ℕ) : A :=
  if k == 0 then a else
    (fixed (if k == 1 then atom .y else pow (atom .y) (mkRawNatLit k))).times a
def byX (a : A) (k : ℕ) : A :=
  if k == 0 then a else
    let b : A := if k == 1 then ⟨atom .x,zero,one⟩
      else ⟨pow (atom .x) (mkRawNatLit k),zero,pow (atom .x) (mkRawNatLit (k-1))⟩
    b.times a
end A
structure Entry where
  i : ℤ
  j : ℤ
  value : A
  deriving Inhabited
namespace Entry
def base (x : Expr) : Entry := ⟨0,0,.fixed x⟩
def lower (r : Entry) (x y : ℤ) :=
  (r.value.byY (r.j-y).toNat).byX (r.i-x).toNat
def finish (r : Entry) :=
  if r.i == -1 && r.j == 0 then r.value.slope
  else (r.lower 0 0).body
def plus (r s : Entry) : Entry :=
  let x := min r.i s.i
  let y := min r.j s.j
  ⟨x,y,(r.lower x y).sum (s.lower x y)⟩
end Entry

def arg (i : Wire.Key) := mkApp (Collect.token ``Term.arg) (toExpr (Scalar.name i))
def minusArg (i : Wire.Key) := mkApp (Collect.token ``Term.neg) (arg i)

abbrev Bank := Std.HashMap Lean.Expr Entry
partial def collect (x : Expr) : StateM Bank Entry := do
  if let some p := (← get)[x]? then return p
  let name := (x.getAppFn.constName?.getD Name.anonymous).getString!
  let a := x.getAppArgs
  let p ← match name with
    | "arg" => do
      let some i := scalarTable[a[1]!]? | panic! "unknown primitive"
      pure (⟨Normal.orderX i,Normal.orderY i,.arg i⟩ : Entry)
    | "zero" | "atom" => pure (Entry.base zero)
    | "one" => pure (Entry.base one)
    | "nat" => pure (Entry.base (mkApp (token ``Term.nat) a[1]!))
    | "add" => do
      if a[1]! == arg .B && a[2]! == minusArg .b then
        pure ⟨1,0,.fixed (atom .gap)⟩
      else if a[1]! == arg .D && a[2]! == minusArg .Dm then
        pure ⟨1,0,.fixed (atom .diff)⟩
      else pure ((← collect a[1]!).plus (← collect a[2]!))
    | "neg" => do
      let q ← collect a[1]!
      pure ⟨q.i,q.j,q.value.flip⟩
    | "mul" => do
      let q ← collect a[1]!
      let r ← collect a[2]!
      pure ⟨q.i+r.i,q.j+r.j,q.value.times r.value⟩
    | "div" => do
      let q ← collect a[1]!
      let r ← collect a[2]!
      pure ⟨q.i-r.i,q.j-r.j,q.value.fraction r.value⟩
    | _ => panic! "unexpected polynomial operation"
  modify fun s => s.insert x p
  return p

def changeRows (r : Collect.Rows) : StateM Bank Collect.Rows := do
  r.mapM fun (k,t) => do
    let y ← t.mapM fun (i,f) => do
      let q ← collect f
      pure (i,q.finish)
    return (k,y)
end EMCProof.Jet.Graph
