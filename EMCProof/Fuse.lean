module

public import EMCProof.Point
public meta import EMCProof.Point
public import EMCProof.Bill
public meta import EMCProof.Bill

public meta section

/-!
Compile the fixed sparse sums to addition and multiplication on naturals.
The constructed functions are inputs to definitional-equality checks in the kernel.
-/
open Lean Elab Command
open Erdos1020 Erdos1020.Domains Erdos1020.Symbolic
open Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Fuse

def add := mkApp2 (mkConst ``Nat.add)
def mul := mkApp2 (mkConst ``Nat.mul)
def div := mkApp2 (mkConst ``Nat.div)
def zero := mkRawNatLit 0
def one := mkRawNatLit 1

structure Fields where
  p : Lean.Expr
  n : Lean.Expr
  m : Lean.Expr
  b : Lean.Expr
  deriving Inhabited

def fields (a : Lean.Expr) : Fields :=
  ⟨mkProj ``Box 0 a, mkProj ``Box 1 a, mkProj ``Box 2 a, mkProj ``Box 3 a⟩

def Fields.box (x : Fields) := mkApp4 (mkConst ``Box.mk) x.p x.n x.m x.b
def Fields.zeroes : Fields := ⟨zero,zero,zero,zero⟩
def Fields.sum (x y : Fields) : Fields :=
  ⟨add x.p y.p,add x.n y.n,add x.m y.m,add x.b y.b⟩
def Fields.flip (x : Fields) : Fields := ⟨x.n,x.p,x.m,x.b⟩
def Fields.crossP (x : Fields) (a b : Lean.Expr) := add (mul x.p a) (mul x.n b)
def Fields.crossN (x : Fields) (a b : Lean.Expr) := add (mul x.p b) (mul x.n a)
def lit (s n : Lean.Expr) : Fields := ⟨mul s n,zero,mul s n,zero⟩
abbrev Mem := Std.HashMap Lean.Expr Fields
def collectData (marked : Bool) : CommandElabM Collect.Rows := do
  let e := Tape.build Collect.ops Tape.fullScript
  let xs := (if marked then [0,1,3,2,4] else [0,1,3]).flatMap Collect.sectionOut
  let v := Tape.run Collect.ops e xs
  let some data := v.mapM id | throwError "non-scalar inverse"
  return Collect.foldRows 14 (data.zipIdx 0)

end EMCProof.Fuse
