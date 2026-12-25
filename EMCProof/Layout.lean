module

public import EMCProof.Slots
public meta import EMCProof.Slots
public import EMCProof.Fuse
public meta import EMCProof.Fuse

public meta section

namespace EMCProof.Fast
open Erdos1020.Slice.Traces.Moments
open Lean Elab Command

/-- The compact system has exactly one order for all the parameter values. -/
def slotList : List Slot := Id.run do
  let mut pos := 13
  let mut out := #[]
  for i in [:6] do
    out := out.push ⟨0,2*i+1,2*i+2,1⟩
  for d in List.replicate 10 1 ++ common ++ List.replicate 218 1 ++ more do
    for i in [:d] do
      for j in [:i+1] do
        out := out.push ⟨d,pos+i,pos+j,if j < i then 2 else 1⟩
    pos := pos + d
  return out.toList

def balanced (ty empty : Expr) (a : Array Expr) : Nat → Expr
  | 0 => mkApp2 (mkConst ``Point.Vec.const) ty (a[0]?.getD empty)
  | n+1 =>
    if a.isEmpty then mkApp2 (mkConst ``Point.Vec.const) ty empty else
    let b := a.zipIdx
    let l := (b.filter fun p => p.2%2 == 0).map Prod.fst
    let r := (b.filter fun p => p.2%2 == 1).map Prod.fst
    mkApp3 (mkConst ``Point.Vec.fork) ty (balanced ty empty l n) (balanced ty empty r n)

def quoteSlot (p : Slot) :=
  mkApp4 (mkConst ``Slot.mk) (mkRawNatLit p.dim) (mkRawNatLit p.left)
    (mkRawNatLit p.right) (mkRawNatLit p.mult)

elab "makePlan " name:ident : command => do
  let a := slotList.toArray.map quoteSlot
  let ty := mkConst ``Slot
  let e := balanced ty (quoteSlot blank) a 13
  let nm := (← getCurrNamespace) ++ name.getId
  liftCoreM <| addDecl (forceExpose := true) <| .defnDecl {
    name := nm, levelParams := []
    type := mkConst ``Plan
    value := mkApp2 (mkConst ``Point.Vec.get) ty e
    hints := .regular 1
    safety := .safe
  }

end EMCProof.Fast
