module

public import EMCProof.Point

@[expose] public section

open Finset Erdos1020 Erdos1020.Slice.Certificate
namespace EMCProof.Fast

/-- A zero dimension denotes one of the free equality multipliers. -/
structure Slot where
  dim : ℕ
  left : ℕ
  right : ℕ
  mult : ℕ
  deriving DecidableEq, Repr, Inhabited

def blank : Slot := ⟨1,0,0,1⟩

abbrev Plan := ℕ → Slot
def row (a : Plan) (o i : ℕ) := (a (o+(tri i+i))).left

def verifyBlock (a : Plan) (o d : ℕ) : Bool :=
  (List.range d).all fun i => (List.range (i+1)).all fun j =>
    decide (a (o+(tri i+j)) = ⟨d,row a o i,row a o j,if j < i then 2 else 1⟩)

def verify (a : Plan) : ℕ → List ℕ → Bool
  | _,[] => true
  | o,d::ds => verifyBlock a o d && verify a (o+tri d) ds

end EMCProof.Fast
