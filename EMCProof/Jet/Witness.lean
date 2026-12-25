module

public import EMCProof.Jet.Gram
public import EMCProof.Jet.Intervals

@[expose] public section

/-!
One natural number per row of the polynomial factors. The witness supplies no
positivity flags, products, interval bounds or signs. The functions below
decode arbitrary natural numbers into real polynomial Gram factors.
-/
namespace EMCProof.Jet
abbrev Payload := ℕ → ℕ
def stride (d l : Degree) := 192*(l.x+1+d.pitch*l.y)
def take (d l : Degree) (v k : ℕ) : Box :=
  let q := stride d l
  let u := v >>> (2*k*q)
  load d l u (u >>> q)

def decode (d : Degree) (u : Payload) : Factors Box where
  free i := take d d (u i) 0
  rows i k := if i = 0 then ⟨0,0,0,0⟩ else take d d.half (u i) k
  zeroTail i q := (u i >>> (2*q*stride d d.half)) == 0

noncomputable def interpret (t : At) (l : Degree) (v k : ℕ) : ℝ :=
  let q := stride t.d l
  let u := v >>> (2*k*q)
  readValue t l u (u >>> q)
noncomputable def actual (t : At) (u : Payload) : Factors ℝ where
  free i := interpret t t.d (u i) 0
  rows i k := if i = 0 then 0 else interpret t t.d.half (u i) k
  zeroTail := (decode t.d u).zeroTail

theorem faithful {t : At} (fit : Suitable t.d) (u : Payload) :
    Encoded t (decode t.d u) (actual t u) := by
  refine ⟨fun _ => load_ok fit _ _ _,?_,fun _ => rfl,?_⟩
  · intro i k
    by_cases e : i = 0
    · simp only [decode,actual,e,ite_true]
      simpa using Has.literal t t.d.half 0
    simp only [decode,actual,ite_eq_right e]
    exact load_ok fit _ _ _
  · intro i q tail k le
    change (u i >>> (2*q*stride t.d t.d.half) == 0) = true at tail
    have bound := eq_of_beq tail
    have hz : u i >>> (2*k*stride t.d t.d.half) = 0 := by
      rw [Nat.shiftRight_eq_div_pow] at bound ⊢
      apply Nat.div_eq_of_lt
      exact lt_of_lt_of_le ((Nat.div_eq_zero_iff_lt (by positivity)).mp bound)
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)))
    simp [actual,interpret,hz,readValue]

end EMCProof.Jet
