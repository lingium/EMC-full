module

public import EMCProof.Sparse
public meta import EMCProof.Sparse

public meta section

/-!
Build literal coefficient expressions in shared form.  This is an elaboration helper.
Each use must be paired with a kernel check of the generated list.
-/
open Lean Erdos1020 Erdos1020.Slice.Traces.Moments Erdos1020.Symbolic
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Collect

deriving instance ToExpr for Wire.Key
deriving instance ToExpr for Wire.Pop
deriving instance ToExpr for Site
deriving instance ToExpr for Scalar

abbrev C := Terms Word Lean.Expr
abbrev N := Option C

def token (s : Name) := mkApp (mkConst s) (mkConst ``Unit)

def unit := token ``Term.one

def rule : Rules Word Lean.Expr where
  le x y := decide (x ≤ y)
  add a b := mkApp2 (token ``Term.add) a b
  zero _ := false
  join x y := sorted (x++y)
  times a b := if a == unit then b else if b == unit then a else mkApp2 (token ``Term.mul) a b
  opposite x := mkApp (token ``Term.neg) x

def power (a : C) : ℕ → C
  | 0 => [([], unit)]
  | j+1 => rule.product (power a j) a

def inv : C → N
  | [] => some []
  | [([],x)] => some [([],mkApp2 (token ``Term.div) unit x)]
  | _ => none

def ops : Tape.Ops N where
  input i := some [([i],unit)]
  arg i := some [([],mkApp (token ``Term.arg) (toExpr i))]
  zero := some []
  one := some [([],unit)]
  nat i := some [([],mkApp (token ``Term.nat) (mkRawNatLit i))]
  add := combine rule.sum
  sub x y := combine rule.sum x (y.map rule.minus)
  mul := combine rule.product
  div x y := combine rule.product x (y.bind inv)
  neg x := x.map rule.minus
  pow x n := x.map fun r => power r n

def list (a : Lean.Expr) (l : List Lean.Expr) : Lean.Expr :=
  let con := mkApp (mkConst ``List.cons [.zero]) a
  l.foldr (fun x xs => mkApp2 con x xs) (mkApp (mkConst ``List.nil [.zero]) a)

def quoteRow (l : C) : Lean.Expr :=
  let a := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let b := mkApp (mkConst ``Code.Term) (mkConst ``Unit)
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) a b
  let pr := mkApp2 (mkConst ``Prod.mk [.zero,.zero]) a b
  list ty (l.map fun (x,y) => mkApp2 pr (list (mkConst ``Nat) (x.map mkRawNatLit)) y)

open Tape
def sectionOut : ℕ → List Step
  | 0 => eqRowsOut
  | 1 => baseRowsOut
  | 2 => traceRowsOut
  | 3 => baseDataOut
  | _ => traceDataOut

elab "expandedRows% " t:num lo:num len:num : term => do
  let tab := Tape.build ops fullScript
  let v := Tape.run ops tab (((sectionOut t.getNat).drop lo.getNat).take len.getNat)
  let some data := v.mapM id | throwError "non-scalar division"
  return list (mkConst ``EMCProof.Sparse.Row) (data.map quoteRow)
end EMCProof.Collect

namespace EMCProof.Collect
open Lean Elab Command Erdos1020.Slice.Traces.Moments.Code
/-- Submit closed literal data directly to the kernel to avoid repeatedly elaborating
the same arithmetic subexpression. The separate reflexivity lemma checks the source. -/
elab "collectRows " constant:ident t:num lo:num len:num : command => do
  let tab := Tape.build ops Tape.fullScript
  let v := Tape.run ops tab (((sectionOut t.getNat).drop lo.getNat).take len.getNat)
  let some data := v.mapM id | throwError "non-scalar division"
  let e := list (mkConst ``EMCProof.Sparse.Row) (data.map quoteRow)
  let id := (← getCurrNamespace) ++ constant.getId
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``EMCProof.Sparse.Row)
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl {
    name := id
    levelParams := []
    type := ty
    value := e
    hints := .abbrev
    safety := .safe
  }
end EMCProof.Collect

namespace EMCProof.Collect
open Lean Elab Command Erdos1020.Slice.Traces.Moments.Code
elab "collectBank " lo:num hi:num : command => do
  let tab := (Tape.build ops Tape.fullScript).reverse.toArray
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``EMCProof.Sparse.Row)
  let ns ← getCurrNamespace
  for i in [lo.getNat:hi.getNat] do
    let some data := (tab[i]!).mapM id | throwError "non-scalar inverse"
    let e := list (mkConst ``EMCProof.Sparse.Row) (data.map quoteRow)
    let id := ns ++ Name.mkSimple ("page" ++ toString i)
    liftCoreM <| addDecl (forceExpose := true) <| .defnDecl {
      name := id, levelParams := [], type := ty, value := e
      hints := .regular 1
      safety := .safe
    }
end EMCProof.Collect
