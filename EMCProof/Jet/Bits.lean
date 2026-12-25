module

public import EMCProof.Jet.Geometric

@[expose] public section

/-! Digit masks, mass and coordinatewise rounding. -/
namespace EMCProof.Jet
open Finset
def Suitable (d : Degree) := d.len ≤ 4096
instance (d : Degree) : Decidable (Suitable d) := inferInstanceAs (Decidable (d.len ≤ 4096))
def blocks (_d : Degree) (a : ℕ) := fun i => Packed.digit B i a
def total (a : ℕ) := a % (B-1)
variable {d l : Degree} {i a : ℕ} {f g : ℕ → ℕ}

theorem size_at (hi : i ∈ range d.len) : f i ≤ size d f :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi

theorem size_cap (h : Suitable d) (le : ∀ i ∈ range d.len, f i ≤ 2*H) :
    size d f < B-1 := by
  have e : size d f ≤ d.len*(2*H) := by
    simpa [size] using sum_le_sum le
  exact lt_of_le_of_lt (e.trans (Nat.mul_le_mul_right _ h)) (by decide)

theorem put_congr (h : ∀ i ∈ range d.len, f i = g i) : put d f = put d g :=
  sum_congr rfl fun i hi => by rw [h i hi]
theorem put_zero (d : Degree) : put d (fun _ => 0) = 0 := by simp [put]
theorem put_add (d : Degree) (f g : ℕ → ℕ) :
    put d (fun i => f i + g i) = put d f + put d g := by simp [put,add_mul,sum_add_distrib]
theorem put_mul (d : Degree) (f : ℕ → ℕ) (c : ℕ) :
    put d (fun i => c * f i) = c * put d f := by simp [put,mul_sum,mul_assoc]
theorem put_sub (e : ∀ i ∈ range d.len, g i ≤ f i) :
    put d (fun i => f i - g i) = put d f - put d g := by
  have a : put d (fun i => f i - g i) + put d g = put d f := by
    rw [← put_add,put,put]
    exact sum_congr rfl fun i hi => by rw [Nat.sub_add_cancel (e i hi)]
  omega

theorem put_total_aux (d : Degree) (f : ℕ → ℕ) : total (put d f) = size d f % (B-1) := by
  unfold total put size
  have base : B % (B-1) = 1 := by decide
  generalize range d.len = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have e : (f i * B^i)%(B-1) = f i%(B-1) := by
      rw [Nat.mul_mod, Nat.pow_mod,base,one_pow,Nat.mod_eq_of_lt (by decide : 1 < B-1),
        Nat.mul_one,Nat.mod_mod]
    rw [sum_insert hi,sum_insert hi,Nat.add_mod,e,ih,← Nat.add_mod]
theorem put_total (h : size d f < B-1) : total (put d f) = size d f :=
  (put_total_aux _ _).trans (Nat.mod_eq_of_lt h)

theorem put_block (small : size d f < B) (hi : i ∈ range d.len) :
    blocks d (put d f) i = f i := by
  unfold blocks put
  rw [Packed.digit_sum (range d.len) B i f (fun k => k) small]
  simp [hi]

theorem put_lt (h : size d f < B) : put d f < B^d.len := by
  have le : put d f ≤ size d f * B^(d.len-1) := by
    rw [put,size,sum_mul]
    refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    exact Nat.pow_le_pow_right pos (by have := mem_range.mp hi; omega)
  have r := Nat.mul_lt_mul_of_pos_right h (pow_pos pos (d.len-1))
  rw [← pow_succ',Nat.sub_add_cancel d.len_pos] at r
  exact le.trans_lt r

theorem restore (h : a < B^d.len) : put d (blocks d a) = a := by
  have e := Packed.read B d.len a
  rw [Nat.div_eq_of_lt h,zero_mul,add_zero] at e
  exact e

theorem and_block (d : Degree) (x y i : ℕ) :
    blocks d (x &&& y) i = blocks d x i &&& blocks d y i := by
  unfold blocks Packed.digit B
  rw [← pow_mul, Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem and_put (x : ℕ) (h : size d f < B) :
    x &&& put d f = put d (fun i => blocks d x i &&& f i) := by
  have small := Nat.lt_of_le_of_lt (Nat.and_le_right (n := x)) (put_lt h)
  have e := restore small
  rw [← e]
  refine put_congr fun i hi => ?_
  rw [and_block,put_block h hi]

theorem and_pair (u : size d f < B) (v : size d g < B) :
    put d f &&& put d g = put d (fun i => f i &&& g i) := by
  rw [and_put _ v]
  refine put_congr fun i hi => ?_
  rw [put_block u hi]

theorem clipped (h : Suitable d) (l : Degree) (a c : ℕ) (hc : c ≤ 2*H) :
    a &&& mask d l c = put d (fun i => if d.In l i then blocks d a i &&& c else 0) := by
  have cap : size d (fun i => if d.In l i then c else 0) < B-1 := by
    apply size_cap h
    intro i _
    split <;> omega
  rw [mask_eq,and_put _ (lt_of_lt_of_le cap (Nat.sub_le _ _)),put,put]
  refine sum_congr rfl fun i hi => ?_
  split <;> simp

def down (d : Degree) (a : ℕ) := (a/S) &&& mask d d (2^128-1)
def trim (d : Degree) (f : ℕ → ℕ) := fun i => if d.In d i then f i/S else 0

theorem slice (d : Degree) (a i : ℕ) :
    blocks d (a/S) i &&& (2^128-1) = blocks d a i / S := by
  unfold blocks Packed.digit
  have e : B = S * 2^128 := by decide
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.div_div_eq_div_mul,Nat.mul_comm S,
    ← Nat.div_div_eq_div_mul,Nat.mod_mod_of_dvd _ (show 2^128 ∣ B by exact ⟨S, by rw [e,Nat.mul_comm]⟩)]
  generalize a / B ^ i = w
  have t := Nat.mod_add_div w B
  rw [← t]
  conv_lhs =>
    rw [e,Nat.mul_assoc, Nat.add_mul_div_left _ _ scalePos, Nat.add_mul_mod_self_left]
  rw [Nat.add_mul_mod_self_left]
  rw [← e,Nat.mod_mod]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul scalePos,Nat.mul_comm,← e]
  exact Nat.mod_lt w pos

theorem down_ok (h : Suitable d) (e : size d f < B) :
    down d (put d f) = put d (trim d f) := by
  rw [down,clipped h d _ _ (by decide)]
  refine put_congr fun i hi => ?_
  simp only [trim,slice,put_block e hi]

theorem trim_le (d : Degree) (f : ℕ → ℕ) (i : ℕ) : trim d f i*S ≤ f i := by
  unfold trim
  split
  · exact Nat.div_mul_le_self _ _
  simp

end EMCProof.Jet
