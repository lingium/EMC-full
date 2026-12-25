module

public import EMCProof.Collect
public meta import EMCProof.Collect
public import EMCProof.Transpose
public meta import EMCProof.Transpose

public meta section

/-! Reify the transpose as a closed Lean value. The soundness argument uses only
definitional equality with the proved transpose in EMCProof.Transpose. -/
open Lean Elab Command Erdos1020 Erdos1020.Symbolic
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Collect

abbrev Bucket := List (ℕ × Lean.Expr)
abbrev Rows := Terms Word Bucket

def merge : AddRules Word Bucket where
  le a b := decide (a ≤ b)
  add := List.append
  zero _ := false

def labelPos (u : C × ℕ) : Rows :=
  u.1.map fun t => (t.1, [(u.2,t.2)])

def foldRows : ℕ → List (C × ℕ) → Rows
  | _, [] => []
  | _, [x] => labelPos x
  | 0, l => l.flatMap labelPos
  | n+1, l =>
    let m := l.length/2
    merge.sum (foldRows n (l.take m)) (foldRows n (l.drop m))

def quoteBuckets (t : Rows) : Lean.Expr :=
  let nat := mkConst ``Nat
  let a := mkApp (mkConst ``List [.zero]) nat
  let gate := mkApp (mkConst ``Erdos1020.Slice.Traces.Moments.Code.Term) (mkConst ``Unit)
  let row := mkApp2 (mkConst ``Prod [.zero,.zero]) nat gate
  let pos := mkApp2 (mkConst ``Prod.mk [.zero,.zero]) nat gate
  let slot := mkApp (mkConst ``List [.zero]) row
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) a slot
  let pr := mkApp2 (mkConst ``Prod.mk [.zero,.zero]) a slot
  list ty <| t.map fun (w,r) =>
    mkApp2 pr (list nat (w.map mkRawNatLit)) (list row (r.map fun (i,x) => mkApp2 pos (mkRawNatLit i) x))

def register (id : Name) (r : Rows) : CommandElabM Unit := do
  let e := quoteBuckets r
  let ty := mkConst ``EMCProof.Sparse.Columns
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl {
    name := id, levelParams := [], type := ty, value := e
    hints := .regular 1
    safety := .safe
  }

elab "buckets " constant:ident t:num lo:num len:num off:num : command => do
  let tab := Tape.build ops Tape.fullScript
  let v := Tape.run ops tab (((sectionOut t.getNat).drop lo.getNat).take len.getNat)
  let some data := v.mapM id | throwError "unexpected inverse"
  let r := foldRows 12 (data.zipIdx off.getNat)
  register ((← getCurrNamespace) ++ constant.getId) r

end EMCProof.Collect

namespace EMCProof.Collect
open Lean Elab Command Erdos1020.Slice.Traces.Moments.Code
elab "coalesce " constant:ident start:num n:num : command => do
  let e := Tape.build ops Tape.fullScript
  let xs := [0,1,3,2,4].flatMap sectionOut
  let v := Tape.run ops e ((xs.drop start.getNat).take n.getNat)
  let some data := v.mapM id | throwError "non-scalar inverse"
  register ((← getCurrNamespace) ++ constant.getId) (foldRows 14 (data.zipIdx start.getNat))
end EMCProof.Collect
