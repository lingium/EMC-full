module

public import EMCProof.Jet.Bits

@[expose] public section

/-! One comparison in each digit, with the sign bit above every coefficient. -/
namespace EMCProof.Jet
open Finset

def select (d : Degree) (a b : ℕ) :=
  let w := ((a+pad d H-b) &&& pad d H)/H
  let v := (H-1)*w
  (a &&& (pad d (H-1)-v)) + (b &&& v)
def meet (f g : ℕ → ℕ) := fun i => min (f i) (g i)
variable {d : Degree} {f g : ℕ → ℕ}

theorem high (a b : ℕ) (ha : a < H) (hb : b < H) :
    (a+H-b) &&& H = H * (if b ≤ a then 1 else 0) := by
  have e : (a+H-b).testBit 178 = decide (b ≤ a) := by
    by_cases k : b ≤ a
    · rw [decide_eq_true k]
      exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
        (show H ≤ a+H-b by omega) (by rw [pow_succ]; unfold H at *; omega)
    rw [decide_eq_false k]
    exact Nat.testBit_lt_two_pow (show a+H-b < H by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i = 178
  · subst i
    rw [e]
    split <;> simp_all [H]
  simp [H,Nat.testBit_two_pow_of_ne (Ne.symm hi)]
  split <;> simp [Nat.testBit_two_pow_of_ne (Ne.symm hi)]

theorem pick (a b : ℕ) (ha : a < H) (hb : b < H) :
    let w := (H-1)*(if b ≤ a then 1 else 0)
    (a &&& (H-1-w)) + (b &&& w) = min a b := by
  dsimp only
  split
  · rename_i e
    rw [Nat.mul_one, Nat.sub_self,Nat.and_zero,Nat.zero_add, min_eq_right e]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow hb
  · rename_i e
    rw [Nat.mul_zero,Nat.sub_zero,Nat.and_zero,Nat.add_zero,min_eq_left (le_of_not_ge e)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow ha

theorem unsigned {a b : ℕ} (h : a < b-1) : a < b := h.trans_le (Nat.sub_le _ _)

theorem select_eq (fit : Suitable d) (lf : size d f < H) (lg : size d g < H) :
    select d (put d f) (put d g) = put d (meet f g) := by
  have bounds (i) (hi : i ∈ range d.len) : f i < H ∧ g i < H :=
    ⟨(size_at hi).trans_lt lf,(size_at hi).trans_lt lg⟩
  let flag i := if g i ≤ f i then 1 else 0
  let w i := (H-1)*flag i
  have hw (i) : w i ≤ H-1 := by unfold w flag; split <;> simp
  have m : H < B := by decide
  have eq : (put d f + pad d H - put d g) &&& pad d H = H * put d flag := by
    simp only [pad_eq]
    rw [← put_add,← put_sub (fun i hi => by have := (bounds i hi).2; omega),
        and_pair,← put_mul,put,put]
    · refine sum_congr rfl fun i hi => ?_
      rw [high _ _ (bounds i hi).1 (bounds i hi).2]
    · apply unsigned
      apply size_cap fit
      intro i hi
      have := (bounds i hi).1
      omega
    · exact unsigned (size_cap fit (fun _ _ => by omega))
  have e : (H * put d flag) / H = put d flag := Nat.mul_div_cancel_left _ (by decide)
  dsimp only [select]
  rw [eq,e,← put_mul]
  change (put d f &&& (pad d (H-1)-put d w)) + (put d g &&& put d w) = _
  rw [pad_eq,← put_sub (fun i _ => hw i),and_pair (lf.trans m)
      (unsigned (size_cap fit (fun i _ => by omega))),
    and_pair (lg.trans m) (unsigned (size_cap fit (fun i _ => (hw i).trans (by omega)))),
    ← put_add,put,put]
  refine sum_congr rfl fun i hi => ?_
  exact congrArg (·*B^i) (pick _ _ (bounds i hi).1 (bounds i hi).2)

def gain (d : Degree) (known : Bool) (a b : ℕ) :=
  let w := select d a b
  if known then total w + (b%B-w%B) else total w

theorem origin_eq (e : size d f < B) : put d f % B = f 0 := by
  simpa [blocks,Packed.digit] using put_block e d.len_zero

theorem gain_eq (h : Suitable d) (known : Bool) (lf : size d f < H) (lg : size d g < H) :
    gain d known (put d f) (put d g) =
    if known then size d (meet f g) + (g 0 - meet f g 0) else size d (meet f g) := by
  have q : size d (meet f g) ≤ size d g := sum_le_sum fun i _ => min_le_right _ _
  have j := lt_trans (lt_of_le_of_lt q lg) (by decide : H < B-1)
  simp only [gain,select_eq h lf lg,put_total j,origin_eq (unsigned j),origin_eq (lg.trans
    (by decide : H < B))]

theorem residual (t : At) (f g : ℕ → ℕ) (known : Bool) :
    let r := if known then size t.d (meet f g) + (g 0 - meet f g 0) else size t.d (meet f g)
    (if known then val t f - val t g else |val t f - val t g|) + 2*(r:ℝ) ≤
      (size t.d f:ℝ) + size t.d g := by
  let p (i : ℕ) := meet f g i
  have e (i : ℕ) : (p i:ℝ) ≤ f i ∧ (p i:ℝ) ≤ g i :=
    ⟨by exact_mod_cast min_le_left (f i) (g i),by exact_mod_cast min_le_right (f i) (g i)⟩
  let z (i : ℕ) := (f i:ℝ)*t.mono i - g i*t.mono i
  have b (i) : |z i| ≤ (f i:ℝ) + g i - 2*p i := by
    unfold z
    rw [← sub_mul,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (t.limited _)).trans ?_
    exact abs_le.mpr ⟨by linarith [(e i).1],by linarith [(e i).2]⟩
  have eq : val t f - val t g = ∑ i ∈ range t.d.len, z i := by rw [val,val,← sum_sub_distrib]
  cases known
  · have a := (abs_sum_le_sum_abs _ (range t.d.len)).trans
      (sum_le_sum (fun i _ => b i))
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at a
    simp only [eq,Bool.false_eq_true,ite_false,size,Nat.cast_sum]
    unfold p at a
    linarith only [a]
  · have a : (∑ i ∈ range t.d.len, (z i + (if i = 0 then 2*((g 0:ℝ)-p 0) else 0))) ≤
        ∑ i ∈ range t.d.len, ((f i:ℝ) + g i - 2*p i) := by
      refine sum_le_sum fun i hi => ?_
      split
      · rename_i h
        subst i
        rw [show z 0 = (f 0:ℝ)-g 0 by simp [z,At.unit]]
        linarith
      · rw [add_zero]
        exact (le_abs_self _).trans (b _)
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq',t.d.len_zero,ite_true] at a
    simp only [eq,ite_true,size,Nat.cast_add,Nat.cast_sub (show meet f g 0 ≤ g 0 from min_le_right _ _),
      Nat.cast_sum]
    unfold p at a
    linarith only [a]

end EMCProof.Jet
