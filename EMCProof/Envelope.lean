module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
A signed interval at a common scale. The mass is an upper bound for the sum
of the positive part, the negative part and the uncertainty.
Only four natural numbers have to be carried through an expression.
-/
namespace EMCProof
structure Box where
  pos : ℕ
  neg : ℕ
  mass : ℕ
  bad : ℕ
  deriving Repr

namespace Box
def exact (s n : ℕ) : Box := ⟨s*n,0,s*n,0⟩

def add (a b : Box) : Box :=
  ⟨a.pos+b.pos,a.neg+b.neg,a.mass+b.mass,a.bad+b.bad⟩
def flip (a : Box) : Box := ⟨a.neg,a.pos,a.mass,a.bad⟩
def scale (m : ℕ) (a : Box) : Box :=
  ⟨m*a.pos,m*a.neg,m*a.mass,a.bad⟩
theorem floor_le (n d : ℕ) : ((n/d:ℕ):ℝ)*d ≤ n := by
  exact_mod_cast Nat.div_mul_le_self n d

theorem ceil_le (n : ℕ) {d : ℕ} (h : 0 < d) : (n:ℝ) ≤ (((n/d:ℕ):ℝ)+1)*d := by
  have e : n ≤ (n/d+1)*d := by
    rw [add_mul,one_mul]
    have := Nat.mod_lt n h
    have := Nat.mod_add_div n d
    rw [Nat.mul_comm d] at this
    omega
  exact_mod_cast e

end Box
end EMCProof
