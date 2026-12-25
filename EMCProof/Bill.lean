module

public import EMCProof.Envelope

@[expose] public section

namespace EMCProof.Box

structure Cost where
  top : ℕ
  credit : ℕ
  bad : ℕ

def Cost.plus (a b : Cost) : Cost := ⟨a.top+b.top,a.credit+b.credit,a.bad+b.bad⟩

def Cost.bounds (s : ℕ) (a : Cost) (u : ℝ) :=
  a.bad = 0 → (s:ℝ)*u + 2*a.credit ≤ a.top

theorem Cost.bounds.plus {s : ℕ} {a b : Cost} {x y : ℝ}
    (h : a.bounds s x) (k : b.bounds s y) : (a.plus b).bounds s (x+y) := by
  intro v
  have e := Nat.add_eq_zero_iff.mp v
  simp only [Cost.plus,Nat.cast_add]
  linarith only [h e.1,k e.2]

def Cost.passes (a : Cost) := (a.bad == 0 && a.top < 2*a.credit : Bool)

theorem Cost.negative {s : ℕ} {a : Cost} {x : ℝ} (hp : a.passes = true)
    (h : a.bounds s x) : x < 0 := by
  have e := Bool.and_eq_true_iff.mp hp
  have t : (a.top:ℝ) < 2*a.credit := by exact_mod_cast (of_decide_eq_true e.2 : a.top < 2*a.credit)
  have z := (h (eq_of_beq e.1)).trans_lt t
  by_contra! nx
  linarith only [z,mul_nonneg (Nat.cast_nonneg (α := ℝ) s) nx]
end EMCProof.Box
