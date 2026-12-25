module

public import EMCProof.Jet.Witness

@[expose] public section

/-!
An offset turns each signed value into a natural. The dot product is then
one natural multiplication per pair. A single correction removes all shifts
at the end of each row or column.
-/
open Finset
namespace EMCProof.Jet.Offset
def R (d : Degree) := 2 ^ stride d d.half
def W (d : Degree) := 2 ^ (stride d d + 20)
def takePos (r : ℕ) (a : Box) := a.pos + r - a.neg

def stripe (d : Degree) (t : ℕ) :=
  (H-1)*((t &&& pad d H)/H) &&& t
def measure (d : Degree) (known : Bool) (mass t : ℕ) :=
  let u := stripe d t
  if known then
    (mass + total t + 2*H - (d.len*H + 2*(total u-u%B) + 2*(t%B)))/2
  else
    (mass + total t - (d.len*H + 2*total u))/2

def credit (d : Degree) (known : Bool) (n p q mass : ℕ) :=
  measure d known mass ((pad d H + p + n*(W d * W d)) - W d*q)

theorem pick_pos (a b : ℕ) (ha : a < H) (_hb : b < H) :
    (H-1)*(if b ≤ a then 1 else 0) &&& (a+H-b) = a-min a b := by
  split
  · rename_i e
    rw [mul_one,min_eq_right e,Nat.and_comm,show a+H-b=a-b+H by omega]
    change (a-b+H) &&& (2^178-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change (a-b+H)%H = _
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · rename_i e
    simp [min_eq_left (le_of_not_ge e)]

variable {d : Degree} {f g : ℕ → ℕ}

theorem stripe_eq (fit : Suitable d) (lf : size d f < H) (lg : size d g < H) :
    stripe d (pad d H + put d f - put d g) = put d (fun i => f i-meet f g i) := by
  have bounds (i) (hi : i ∈ range d.len) : f i < H ∧ g i < H :=
    ⟨(size_at hi).trans_lt lf,(size_at hi).trans_lt lg⟩
  let flag i := if g i ≤ f i then 1 else 0
  let w i := (H-1)*flag i
  let s i := f i+H-g i
  have t : size d s < B := by
    apply unsigned
    apply size_cap fit
    intro i hi
    have := (bounds i hi).1
    unfold s
    omega
  have v : size d w < B := by
    apply unsigned
    apply size_cap fit
    intro i hi
    unfold w flag
    split <;> simp
    omega
  have e : pad d H + put d f - put d g = put d s := by
    rw [Nat.add_comm,pad_eq,← put_add,← put_sub (fun i hi => by have := (bounds i hi).2; omega)]
  have b : (put d s &&& pad d H) = H * put d flag := by
    rw [pad_eq,and_pair t (unsigned (size_cap fit (fun _ _ => by omega))),← put_mul]
    apply put_congr
    intro i hi
    exact high _ _ (bounds i hi).1 (bounds i hi).2
  rw [stripe,e,b,Nat.mul_div_cancel_left _ (by decide : 0 < H),← put_mul,and_pair v t]
  apply put_congr
  intro i hi
  exact pick_pos _ _ (bounds i hi).1 (bounds i hi).2

theorem measure_eq (fit : Suitable d) (lf : size d f < H) (lg : size d g < H)
    (known : Bool) :
    measure d known (size d f+size d g) (pad d H + put d f - put d g) =
       gain d known (put d f) (put d g) := by
  let s i := f i+H-g i
  let r i := f i-meet f g i
  have bounds (i) (hi : i ∈ range d.len) : f i < H ∧ g i < H :=
    ⟨(size_at hi).trans_lt lf,(size_at hi).trans_lt lg⟩
  have t : size d s < B-1 := by
    apply size_cap fit
    intro i hi
    have := (bounds i hi).1
    unfold s
    omega
  have v : size d r < B-1 := by
    apply size_cap fit
    intro i hi
    have := (bounds i hi).1
    unfold r
    omega
  have e : pad d H + put d f - put d g = put d s := by
    rw [Nat.add_comm,pad_eq,← put_add,← put_sub (fun i hi => by have := (bounds i hi).2; omega)]
  have j : size d s + size d g = size d f + d.len*H := by
    have e : d.len*H = ∑ _ ∈ range d.len, H := by simp
    rw [size,size,size,← sum_add_distrib,e,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    exact Nat.sub_add_cancel (by have := (bounds i hi).2;omega)
  have k : size d r + size d (meet f g) = size d f := by
    rw [size,size,size,← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (min_le_left _ _)
  have m : r 0 + meet f g 0 = f 0 := Nat.sub_add_cancel (min_le_left _ _)
  have n : s 0 + g 0 = f 0 + H := Nat.sub_add_cancel (by have := (bounds 0 d.len_zero).2;omega)
  have p : r 0 ≤ size d r := size_at d.len_zero
  have q : meet f g 0 ≤ g 0 := min_le_right _ _
  dsimp only [measure]
  rw [stripe_eq fit lf lg,e,put_total t,put_total v,origin_eq (unsigned t),origin_eq (unsigned v),
      gain_eq fit known lf lg]
  cases known <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

end EMCProof.Jet.Offset
