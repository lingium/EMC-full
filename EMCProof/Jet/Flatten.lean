module

public import EMCProof.Jet.Core0To602
public meta import EMCProof.Jet.Core0To602
public import EMCProof.Jet.Tag0To1891
public meta import EMCProof.Jet.Tag0To1891
public meta import Lean.Util.ShareCommon

public meta section

/-! Assemble the already verified pages with one shared set of bound variables.
All inputs of the check remain abstract in the equality proof. -/
open Lean Elab Command Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet.Inline

partial def tree (root : Name) : CoreM Expr := do
  let some value := (← getConstInfo root).value? | throwError "no body for {root}"
  let stmt := value.consumeMData
  if stmt.isAppOfArity ``together 2 then
    let args := stmt.getAppArgs
    let l := (← tree args[0]!.constName!).getAppArgs
    let r := (← tree args[1]!.constName!).getAppArgs
    return mkApp3 (mkConst ``Box.Cost.mk)
      (Fuse.add l[0]! r[0]!) (Fuse.add l[1]! r[1]!) (Fuse.add l[2]! r[2]!)
  let mut body := stmt
  for _ in [:5] do
    unless body.isLambda do throwError "unexpected function shape in {root}"
    body := body.bindingBody!.consumeMData
  unless body.isAppOfArity ``Box.Cost.mk 3 do throwError "no cost constructor in {root}"
  return body

elab "joinPages " nm:ident tag:num : command => do
  let name := (← getCurrNamespace) ++ nm.getId
  let which := if tag.getNat == 0 then ``computeCore0To602 else ``computeTag0To1891
  let body ← liftCoreM (tree which)
  let fn (a : Name) := mkForall .anonymous .default (mkConst a) (mkConst ``Box)
  let term := mkLambda `a .default (mkConst ``Tier) <| mkLambda `d .default (mkConst ``Degree) <|
    mkLambda `u .default (fn ``Normal.Atom) <| mkLambda `v .default (fn ``Scalar) <|
      mkLambda `p .default (mkApp (mkConst ``Factors) (mkConst ``Box)) body
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl {
    name, levelParams := [], type := mkConst ``Engine, value := Lean.ShareCommon.shareCommon term
    hints := .regular 1, safety := .safe
  }
end EMCProof.Jet.Inline
