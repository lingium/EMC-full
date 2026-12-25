module

public import Vendor.Erdos1020General.ChordEquations
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.List.Basic

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/WeightProduct.lean -/
section FileWeightProduct
/-! The two finite product representations of the reciprocal of D.
The parameter m counts the marks, so the matching size is m+1. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {n m k r : ℕ}

theorem inv_b (hk : 2 ≤ k) (hr : 2 ≤ r) :
    1 / lowWeight k r = 1 / failure k r - 1 / ((r:ℝ)-1) := by
  have a := failure_pos hk hr
  have e := failure_ratio hk hr
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have pos : (0:ℝ) < r := by positivity
  rw [eMin] at e
  field_simp at e
  rw [lowWeight,div_div_eq_mul_div,one_mul]
  field_simp
  linarith only [e]

theorem exchange (room : m+r ≤ n) :
    (n.choose r : ℝ) / (n-m).choose r = (n.choose m : ℝ) / (n-r).choose m := by
  have a : (0:ℝ) < (n-m).choose r := by exact_mod_cast Nat.choose_pos (show r ≤ n-m by omega)
  have b : (0:ℝ) < (n-r).choose m := by exact_mod_cast Nat.choose_pos (show m ≤ n-r by omega)
  rw [div_eq_div_iff a.ne' b.ne']
  have h := Nat.choose_mul (n := n) (k := m+r) (s := m) (by omega)
  rw [Nat.add_sub_cancel_left,Nat.choose_symm_add,
    Nat.choose_mul (show r ≤ m+r by omega),Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem asc (u v j : ℕ) :
    (((u+j-1).choose j : ℕ) : ℝ) / (v+j-1).choose j =
      ∏ i ∈ range j, ((u:ℝ)+i)/(v+i) := by
  have pos : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [prod_div_distrib,← mul_div_mul_left _ _ pos.ne']
  simp only [← Nat.cast_mul,← Nat.ascFactorial_eq_factorial_mul_choose',
    Nat.ascFactorial_eq_prod_range,Nat.cast_prod,Nat.cast_add]

theorem desc (u v j : ℕ) :
    (u.choose j : ℝ) / v.choose j =
      ∏ i ∈ range j, ((u-i : ℕ):ℝ)/(v-i : ℕ) := by
  have pos : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [prod_div_distrib,← mul_div_mul_left _ _ pos.ne']
  simp only [← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range,Nat.cast_prod]

def ratio (m r i : ℕ) : ℝ := ((m:ℝ)*r+i)/((m:ℝ)*(r-1)+i)

theorem by_rank (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r = ∏ i ∈ range r, ratio m r i := by
  have e := asc (m*r) (m*(r-1)) r
  have a : (m+1)*r-1 = m*r+r-1 := by rw [Nat.succ_mul]
  have b : (m+1)*r-1-(m+1-1) = m*(r-1)+r-1 := by
    have le : m ≤ m*r := by simpa using Nat.mul_le_mul_left m (by omega : 1 ≤ r)
    rw [a,Nat.mul_sub,Nat.mul_one]
    omega
  rw [failure,div_div_eq_mul_div,one_mul,b,a,e]
  simp only [ratio,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]

def ratioM (m r i : ℕ) : ℝ := (((m:ℝ)+1)*r-(i+1))/((m:ℝ)*r-(i+1))

theorem by_marks (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r = ∏ i ∈ range m, ratioM m r i := by
  have size : m+r ≤ (m+1)*r-1 := by
    have := Nat.mul_le_mul_left m hr
    rw [Nat.succ_mul]
    omega
  rw [failure,div_div_eq_mul_div,one_mul,Nat.add_sub_cancel,exchange size,desc]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (show i ≤ (m+1)*r-1 by omega),
    Nat.cast_sub (show i ≤ (m+1)*r-1-r by omega),Nat.cast_sub (show r ≤ (m+1)*r-1 by omega),
    Nat.cast_sub (show 1 ≤ (m+1)*r by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,ratioM]
  ring

end Erdos1020.Slice.Weights
end
end FileWeightProduct

/- Erdos1020General/WeightThird.lean -/
section FileWeightThird
/-! A telescoping bound on a binomial tail proves b ≥ 1/3 without
using real analysis. The same product estimate gives D ≥ 1/4. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}

def term (r : ℕ) (z : ℝ) (i : ℕ) := z^i * (r.choose i : ℝ)

theorem term_sum (r : ℕ) (z : ℝ) :
    (1+z)^r = ∑ i ∈ range (r+1), term r z i := by
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one,term]

theorem term_step (r : ℕ) (z : ℝ) (hi : i ≤ r) :
    ((i:ℝ)+1) * term r z (i+1) = ((r:ℝ)-i) * z * term r z i := by
  have recur := congrArg (fun q : ℕ => (q:ℝ)) (Nat.choose_succ_right_eq r i)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi] at recur
  unfold term
  rw [pow_succ]
  linear_combination z^(i+1) * recur

theorem term_pos {z : ℝ} (hz : 0 ≤ z) (r i : ℕ) : 0 ≤ term r z i := by
  unfold term
  positivity

theorem telescope (hr : 2 ≤ r) {j : ℕ} (hj : 2 ≤ j) (ub : j ≤ r+1) :
    let z := 1/((r:ℝ)-1)
    r * (∑ i ∈ range j, term r z i) + 2*((r:ℝ)-1) * term r z j ≤ r*(3+z) := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have p : 0 < (r:ℝ)-1 := by linarith
  let z := 1/((r:ℝ)-1)
  have hz : 0 ≤ z := (one_div_pos.mpr p).le
  induction j, hj using Nat.le_induction with
  | base =>
    have e := term_step r z (by omega : 1 ≤ r)
    norm_num [term] at e
    norm_num [sum_range_succ,term]
    unfold z at e
    field_simp at e ⊢
    linarith only [e]
  | succ j hj ih =>
    have a := term_step r z (by omega : j ≤ r)
    have lower : (2:ℝ) ≤ j := by exact_mod_cast hj
    have le : 2 * term r z (j+1) ≤ ((r:ℝ)-2)*z*term r z j :=
      calc
        _ ≤ ((j:ℝ)+1) * term r z (j+1) :=
          mul_le_mul_of_nonneg_right (by linarith) (term_pos hz _ _)
        _ = _ := a
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hz) (term_pos hz _ _)
    have step := mul_le_mul_of_nonneg_left le p.le
    rw [← mul_assoc _ (_ * z),← mul_assoc _ _ z, mul_right_comm _ _ z,
      show ((r:ℝ)-1)*z=1 from mul_one_div_cancel p.ne'] at step
    change (r:ℝ) * (∑ i ∈ range (j+1), term r z i) +
      2*((r:ℝ)-1) * term r z (j+1) ≤ r*(3+z)
    rw [sum_range_succ]
    linarith only [step,ih (by omega)]

theorem binomial_upper (hr : 2 ≤ r) :
    (1+1/((r:ℝ)-1))^r ≤ 3+1/((r:ℝ)-1) := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have a := telescope hr (show 2 ≤ r+1 by omega) le_rfl
  rw [term_sum]
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_right
    (mul_nonneg (by positivity) (term_pos (one_div_pos.mpr p).le r (r+1)))).trans a) (by positivity)

theorem inv_D_upper (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r ≤ 3+1/((r:ℝ)-1) := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [by_rank hm hr]
  refine le_trans ?_ (binomial_upper hr)
  rw [← card_range r]
  rw [← prod_const]
  simp only [card_range]
  refine prod_le_prod₀ (fun i _ => by unfold ratio; positivity) (fun i _ => ?_)
  have den : 0 < (m:ℝ)*((r:ℝ)-1)+i := by positivity
  rw [ratio,div_le_iff₀ den]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) i]

theorem third (hk : 2 ≤ m) (hr : 2 ≤ r) : 1/3 ≤ lowWeight m r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have h := inv_D_upper (by omega : 1 ≤ k) hr
  have a : 1/lowWeight (k+1) r ≤ 3 := by rw [inv_b hk hr]; linarith
  rw [div_le_iff₀ (low_pos hk hr)] at a
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
  linarith

end Erdos1020.Slice.Weights
end
end FileWeightThird

/- Erdos1020General/WeightSum.lean -/
section FileWeightSum
/-! A rational tangent inequality for the product over marks. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}

theorem prod_sum (n : ℕ) (g : ℕ → ℝ) (p : ∀ i < n, 0 ≤ g i) :
    1 + ∑ i ∈ range n, g i ≤ ∏ i ∈ range n, (1+g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => p i (by omega))
    have h := p n (by omega)
    rw [prod_range_succ,sum_range_succ]
    have hn : 0 ≤ ∑ i ∈ range n, g i :=
      sum_nonneg fun i hi => p i (Nat.lt_succ_of_lt (mem_range.mp hi))
    linarith only [mul_le_mul_of_nonneg_right prev (add_nonneg zero_le_one h),mul_nonneg hn h]

theorem sum_index (m : ℕ) :
    ∑ i ∈ range m, (i:ℝ) = (m:ℝ)*(m-1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

def adjust (m r i : ℕ) := ((i:ℝ)+1) / (((m:ℝ)+1)*(m*r-(i+1)))

def power (m : ℕ) := (1+1/(m:ℝ))^m

theorem denom (hm : 1 ≤ m) (hr : 2 ≤ r) (hi : i < m) :
    0 < (m:ℝ)*r-(i+1) := by
  have a : 2*m ≤ m*r := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left m hr
  exact sub_pos.mpr (by exact_mod_cast (show i+1 < m*r by omega))

theorem factor (hm : 1 ≤ m) (hr : 2 ≤ r) (hi : i < m) :
    ratioM m r i = (1+1/(m:ℝ)) * (1+adjust m r i) := by
  have a := denom hm hr hi
  rw [ratioM,adjust]
  field_simp
  ring

theorem tangent (hm : 1 ≤ m) (hr : 2 ≤ r) (hi : i < m) :
    (4*(r:ℝ)*((i:ℝ)+1)-m) / ((m:ℝ)*(m+1)*(2*r-1)^2) ≤ adjust m r i := by
  have a := denom hm hr hi
  have b : 0 < 2*(r:ℝ)-1 := by linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  rw [adjust]
  have z : 0 ≤ (r:ℝ) * ((m:ℝ)-2*((i:ℝ)+1))^2 := by positivity
  rw [div_le_div_iff₀ (by positivity) (mul_pos (by positivity) a)]
  linarith only [mul_nonneg (by positivity : 0 ≤ (m:ℝ)+1) z]

theorem sum_adjust (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/(2*(r:ℝ)-1) ≤ ∑ i ∈ range m, adjust m r i := by
  have b : 0 < 2*(r:ℝ)-1 := by linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  refine le_trans ?_ (sum_le_sum fun i hi => tangent hm hr (mem_range.mp hi))
  rw [← sum_div,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_index]
  simp only [sum_const,card_range,nsmul_eq_mul]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem lower_inv (hm : 1 ≤ m) (hr : 2 ≤ r) :
    power m * (1+1/(2*(r:ℝ)-1)) ≤ 1/failure (m+1) r := by
  have h := prod_sum m (adjust m r) (fun i hi =>
    div_nonneg (by positivity) (mul_pos (by positivity) (denom hm hr hi)).le)
  have f : (∏ i ∈ range m, ratioM m r i) =
      power m * ∏ i ∈ range m, (1+adjust m r i) := calc
    _ = ∏ i ∈ range m, ((1+1/(m:ℝ)) * (1+adjust m r i)) :=
      prod_congr rfl fun i hi => factor hm hr (mem_range.mp hi)
    _ = _ := by rw [prod_mul_distrib,prod_const,card_range,power]
  rw [by_marks hm hr,f]
  exact mul_le_mul_of_nonneg_left ((add_le_add_right (sum_adjust hm hr) _).trans h)
    (by unfold power; positivity)

end Erdos1020.Slice.Weights
end
end FileWeightSum

/- Erdos1020General/WeightPower.lean -/
section FileWeightPower
/-! Elementary bounds on (1 + 1/m)^m. Keep four terms and charge a
geometric tail for the upper estimate. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m i : ℕ}

theorem power_pos (m : ℕ) : 0 < power m := by unfold power; positivity

theorem power_succ (hm : 1 ≤ m) : power m ≤ power (m+1) := by
  let z := -1/((m:ℝ)+1)^2
  have lower : -2 ≤ z := by
    unfold z
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  have h : 1+1/((m:ℝ)+1) = (1+1/(m:ℝ)) * (1+z) := by
    unfold z
    field_simp
    ring
  have b : 1 ≤ (1+m*z) * (1+1/((m:ℝ)+1)) := by
    unfold z
    field_simp
    linarith
  have c := b.trans (mul_le_mul_of_nonneg_right (one_add_mul_le_pow lower m) (by positivity))
  rw [power,power,Nat.cast_succ,pow_succ]
  conv_rhs => lhs; rw [h,mul_pow]
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) c

theorem power_mono {l : ℕ} (hl : 1 ≤ l) (h : l ≤ m) : power l ≤ power m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (power_succ (by omega))

theorem term_ratio (hm : 1 ≤ m) (hi : i ≤ m) :
    ((i:ℝ)+1) * term m (1/m) (i+1) ≤ term m (1/m) i := by
  rw [term_step _ _ hi]
  apply mul_le_of_le_one_left (term_pos (by positivity) _ _)
  rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) i]

theorem power_budget (hm : 3 ≤ m) {j : ℕ} (hj : 4 ≤ j) (ub : j ≤ m+1) :
    4 * (∑ i ∈ range j, term m (1/m) i) + 5 * term m (1/m) j ≤ 87/8 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h := fun i (hi : i ≤ m) => term_ratio (by omega : 1 ≤ m) hi
    have e : term m (1/m) 0 = 1 := by simp [term]
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
    have a := h 0 (by omega)
    have b := h 1 (by omega)
    have c := h 2 (by omega)
    have d := h 3 hm
    norm_num at a b c d e ⊢
    linarith only [e,a,b,c,d]
  | succ j hj ih =>
    have h : (4:ℝ) ≤ j := by exact_mod_cast hj
    have e := term_ratio (by omega : 1 ≤ m) (by omega : j ≤ m)
    have t : 5 * term m (1/m) (j+1) ≤ term m (1/m) j :=
      (mul_le_mul_of_nonneg_right (by linarith : (5:ℝ) ≤ (j:ℝ)+1)
        (term_pos (by positivity) _ _)).trans e
    rw [sum_range_succ]
    linarith only [ih (by omega),t]

theorem power_upper (hm : 1 ≤ m) : power m ≤ 87/32 := by
  by_cases small : m ≤ 2
  · interval_cases m <;> norm_num [power]
  have e := power_budget (by omega : 3 ≤ m) (by omega : 4 ≤ m+1) le_rfl
  rw [power,term_sum]
  linarith only [e,term_pos (show (0:ℝ) ≤ 1/m by positivity) m (m+1)]

end Erdos1020.Slice.Weights
end
end FileWeightPower

/- Erdos1020General/WeightLimit.lean -/
section FileWeightLimit
/-! The limiting weight is an upper bound at every rank. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}

theorem inv_two (hm : 1 ≤ m) :
    1 / lowWeight (m+1) 2 = 3 - 2/((m:ℝ)+1) := by
  rw [inv_b (by omega) (by decide),by_rank hm (by decide)]
  norm_num [ratio,prod_range_succ]
  field_simp
  ring

theorem two (hm : 3 ≤ m) : power m ≤ 1 / lowWeight (m+1) 2 := by
  rw [inv_two (by omega)]
  by_cases small : m ≤ 6
  · interval_cases m <;> norm_num [power]
  have a : (8:ℝ) ≤ m+1 := by exact_mod_cast (show 8 ≤ m+1 by omega)
  have b : 2 / ((m:ℝ)+1) ≤ 1/4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith only [b,power_upper (by omega : 1 ≤ m)]

theorem enough (hm : 1 ≤ m) (hr : 2 ≤ r)
    (test : (2*(r:ℝ)-1) ≤ power m * ((r:ℝ)-1)) :
    power m ≤ 1/lowWeight (m+1) r := by
  have b : (2:ℝ) ≤ r := by exact_mod_cast hr
  have p : 0 < 2*(r:ℝ)-1 := by linarith
  have t : 0 < (r:ℝ)-1 := by linarith
  have le : 1/((r:ℝ)-1) ≤ power m * (1/(2*(r:ℝ)-1)) := by
    rw [← div_eq_mul_one_div,div_le_div_iff₀ t p,one_mul]
    exact test
  rw [inv_b (by omega) hr]
  linarith only [le,lower_inv hm hr]

theorem three (hm : 3 ≤ m) : power m ≤ 1/lowWeight (m+1) 3 := by
  by_cases small : m ≤ 5
  · rw [inv_b (by omega) (by decide),by_rank (by omega) (by decide)]
    interval_cases m <;> norm_num [power,prod_range_succ,ratio]
  have a := power_mono (by decide) (by omega : 6 ≤ m)
  have h : (5:ℝ)/2 ≤ power 6 := by norm_num [power]
  apply enough (by omega) (by decide)
  push_cast
  linarith only [a,h]

theorem three_marks (hm : 3 ≤ m) : (64:ℝ)/27 ≤ power m := by
  refine le_trans ?_ (power_mono (by decide) hm)
  norm_num [power]

theorem inv_limit (hm : 3 ≤ m) (hr : 2 ≤ r) : power m ≤ 1 / lowWeight (m+1) r := by
  obtain rfl | hr := hr.eq_or_lt
  · exact two hm
  rcases (show 3 ≤ r by omega).eq_or_lt with rfl | h
  · exact three hm
  have a : (4:ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  apply enough (by omega) (by omega)
  linarith only [a,mul_le_mul_of_nonneg_right (three_marks hm)
    (by linarith : 0 ≤ (r:ℝ)-1)]

theorem upper_limit (hm : 3 ≤ m) (hr : 2 ≤ r) : lowWeight (m+1) r ≤ 1/power m := by
  rw [le_div_iff₀ (power_pos _),mul_comm]
  exact (le_div_iff₀ (low_pos (by omega) hr)).mp (inv_limit hm hr)

theorem upper (hk : 4 ≤ m) (hr : 2 ≤ r) : lowWeight m r ≤ 27/64 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  refine (upper_limit (by omega) hr).trans ?_
  rw [div_le_iff₀ (power_pos _)]
  linarith only [three_marks (by omega : 3 ≤ m)]

end Erdos1020.Slice.Weights
end
end FileWeightLimit

/- Erdos1020General/WeightApprox.lean -/
section FileWeightApprox
/-! Seven binomial terms prove the affine upper bound for b. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}

def early (x : ℝ) :=
  1957/720 - 65*x/48 + 173*x^2/144 - 47*x^3/48 + 209*x^4/360 - x^5/6

def linear (x : ℝ) := 46/125*(1+x/2)

theorem term_next (hm : 1 ≤ m) (hi : i ≤ m) :
    term m (1/m) (i+1) = ((1 - (i:ℝ)*(1/m)) / (i+1)) * term m (1/m) i := by
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
  rw [term_step _ _ hi]
  field_simp

theorem seven (hm : 6 ≤ m) : early (1/m) ≤ power m := by
  have p {i : ℕ} (h : i ≤ m) := term_next (show 1 ≤ m by omega) h
  have f : (∑ i ∈ range 7, term m (1/m) i) = early (1/m) := by
    simp only [sum_range_succ,sum_range_zero]
    rw [p (by omega : 5 ≤ m),p (by omega : 4 ≤ m),p (by omega : 3 ≤ m),
      p (by omega : 2 ≤ m),p (by omega : 1 ≤ m),p (by omega : 0 ≤ m)]
    rw [show term m (1/m) 0 = 1 by simp [term]]
    unfold early
    push_cast
    ring
  rw [← f,power,term_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
    term_pos (by positivity) _ _

theorem linear_sign (hm : 6 ≤ m) : 1 ≤ early (1/m) * linear (1/m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.cast_add,early,linear]
  push_cast
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem power_linear (hm : 3 ≤ m) : 1 ≤ power m * linear (1/m) := by
  by_cases small : m ≤ 5
  · interval_cases m <;> norm_num [power,linear]
  have h : 6 ≤ m := by omega
  exact (linear_sign h).trans (mul_le_mul_of_nonneg_right (seven h) (by unfold linear; positivity))

theorem affine (hm : 3 ≤ m) (hr : 2 ≤ r) : lowWeight (m+1) r ≤ linear (1/m) := by
  refine (upper_limit hm hr).trans ?_
  rw [div_le_iff₀ (power_pos m),mul_comm]
  exact power_linear hm

end Erdos1020.Slice.Weights
end
end FileWeightApprox

/- Erdos1020General/WeightRatio.lean -/
section FileWeightRatio
/-! The quotient of adjacent failure probabilities. Working before the
normalization to b makes its linear terms telescope into the same
two-sided estimate at every rank. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}

def shift (m r i : ℕ) :=
  (i:ℝ) / (((m:ℝ)*(r-1)+i)*(((m:ℝ)-1)*r+i))

theorem shift_pos (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) : 0 ≤ shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  unfold shift
  positivity

theorem shift_ratio (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) :
    ratio m r i / ratio (m-1) r i = 1+shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [ratio,ratio,shift,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  have c : 0 < ((m:ℝ)-1)*(r-1)+i := by positivity
  have d : 0 < ((m:ℝ)-1)*r+i := by positivity
  have e : 0 < (m:ℝ)*(r-1)+i := by positivity
  field_simp
  ring

theorem shifted (hm : 2 ≤ m) (hr : 2 ≤ r) :
    failure m r / failure (m+1) r = ∏ i ∈ range r, (1+shift m r i) := by
  have a := by_rank (show 1 ≤ m-1 by omega) hr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at a
  have b : failure m r / failure (m+1) r =
      (1 / failure (m+1) r) / (1 / failure m r) := by rw [div_div_div_comm 1,div_one,one_div_div]
  rw [b,by_rank (by omega) hr,a,← prod_div_distrib]
  exact prod_congr rfl fun i _ => shift_ratio hm hr i

theorem shift_lower (hm : 2 ≤ m) (hr : 2 ≤ r) (hi : i < r) :
    (i:ℝ) / ((m:ℝ)*(m+1)*r*(r-1)) ≤ shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have c : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
  rw [shift,show (m:ℝ)*(m+1)*r*(r-1) = ((m:ℝ)+1)*(r-1)*(m*r) by ring]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

theorem shift_upper (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) :
    shift m r i ≤ (i:ℝ) / ((m:ℝ)*(m-1)*r*(r-1)) := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [shift,show (m:ℝ)*(m-1)*r*(r-1) = (m:ℝ)*(r-1)*((m-1)*r) by ring]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
      (by positivity) (by positivity))

theorem shift_sum (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1/(2*(m:ℝ)*(m+1)) ≤ ∑ i ∈ range r, shift m r i ∧
    ∑ i ∈ range r, shift m r i ≤ 1/(2*(m:ℝ)*(m-1)) := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  constructor
  · refine le_trans ?_ (sum_le_sum fun i hi => shift_lower hm hr (mem_range.mp hi))
    rw [← sum_div,sum_index]
    field_simp
    exact le_rfl
  refine le_trans (sum_le_sum fun i _ => shift_upper hm hr i) ?_
  rw [← sum_div,sum_index]
  field_simp
  exact le_rfl

end Erdos1020.Slice.Weights
end
end FileWeightRatio

/- Erdos1020General/WeightGap.lean -/
section FileWeightGap
/-! A rational interval for the difference between adjacent weights. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}

theorem prod_sum_upper (n : ℕ) (g : ℕ → ℝ) (p : ∀ i, 0 ≤ g i) :
    (1-∑ i ∈ range n, g i) * (∏ i ∈ range n, (1+g i)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ ∑ i ∈ range n, g i := sum_nonneg fun i _ => p i
    have hp : 0 ≤ ∏ i ∈ range n, (1+g i) := prod_nonneg fun i _ => add_nonneg zero_le_one (p i)
    rw [prod_range_succ,sum_range_succ]
    linarith only [ih,mul_nonneg (mul_nonneg (p n) (add_nonneg hn (p n))) hp]

theorem ratio_low (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1/(2*(m:ℝ)*(m+1)) ≤ failure m r / failure (m+1) r - 1 := by
  rw [shifted hm hr,le_sub_iff_add_le,add_comm]
  exact (add_le_add_right (shift_sum hm hr).1 _).trans
    (prod_sum r (shift m r) (fun i _ => shift_pos hm hr i))

theorem ratio_high (hm : 2 ≤ m) (hr : 2 ≤ r) :
    failure m r / failure (m+1) r - 1 ≤ 1/(2*(m:ℝ)*(m-1)-1) := by
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  have b : 0 < (m:ℝ)-1 := by linarith
  have c : 0 < 2*(m:ℝ)*(m-1)-1 := by nlinarith
  have d := prod_sum_upper r _ (shift_pos hm hr)
  rw [← shifted hm hr] at d
  have p := div_pos (failure_pos hm hr) (failure_pos (by omega : 2 ≤ m+1) hr)
  have e := (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (shift_sum hm hr).2 1) p.le).trans d
  generalize failure m r / failure (m+1) r = z at e ⊢
  rw [le_div_iff₀ c]
  field_simp at e
  linarith only [e]

theorem normalized (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowWeight m r / failure m r = 1 + lowWeight m r / ((r:ℝ)-1) := by
  have u := inv_b hm hr
  have p := low_pos hm hr
  have h := congrArg (lowWeight m r * ·) u
  rw [mul_one_div_cancel p.ne',mul_sub,← div_eq_mul_one_div,← div_eq_mul_one_div] at h
  linarith only [h]

theorem gap_identity (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowWeight m r - lowWeight (m+1) r =
      lowWeight (m+1) r * (1+lowWeight m r/((r:ℝ)-1)) *
        (failure m r / failure (m+1) r - 1) := by
  have pos := failure_pos hm hr
  have z : lowWeight (m+1) r * (1+lowWeight m r/((r:ℝ)-1)) *
      (failure m r / failure (m+1) r) = lowWeight m r * (1+lowWeight (m+1) r/((r:ℝ)-1)) := by
    rw [← normalized hm hr,← normalized (by omega) hr]
    field_simp
  rw [mul_sub,z]
  ring

theorem delta (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1 / (6*(m:ℝ)*(m+1)) ≤ lowWeight m r - lowWeight (m+1) r := by
  have p := low_pos hm hr
  have t : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have a := (third (by omega : 2 ≤ m+1) hr).trans
    (le_mul_of_one_le_right (low_pos (by omega) hr).le
      (le_add_of_nonneg_right (div_nonneg p.le t.le)))
  rw [gap_identity hm hr]
  refine le_trans ?_ (mul_le_mul a (ratio_low hm hr) (by positivity) (by positivity))
  field_simp
  norm_num

end Erdos1020.Slice.Weights
end
end FileWeightGap

/- Erdos1020General/WeightSharp.lean -/
section FileWeightSharp
/-! Relative error in the weights and a uniform lower bound in the tails. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}

theorem delta_cap (hm : 4 ≤ m) (hr : 2 ≤ r) :
    lowWeight m r - lowWeight (m+1) r ≤ lowWeight (m+1) r * (1/(m:ℝ))^2 := by
  have pm : (4:ℝ) ≤ m := by exact_mod_cast hm
  have pr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have pos := low_pos (by omega : 2 ≤ m+1) hr
  have t : 0 < (r:ℝ)-1 := by linarith
  have d : 0 < 2*(m:ℝ)*(m-1)-1 := by nlinarith
  have c : 1+lowWeight m r/((r:ℝ)-1) ≤ 91/64 := by
    have le : lowWeight m r / ((r:ℝ)-1) ≤ 27/64 := (div_le_iff₀ t).mpr
      (by linarith only [upper hm hr,pr])
    linarith only [le]
  have z : 91/64 * (1/(2*(m:ℝ)*(m-1)-1)) ≤ (1/(m:ℝ))^2 := by
    rw [← div_eq_mul_one_div,div_pow,div_le_div_iff₀ d (by positivity)]
    nlinarith only [pm,sq_nonneg ((m:ℝ)-4)]
  rw [gap_identity (by omega) hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul c (ratio_high (by omega) hr)
      (le_trans (by positivity) (ratio_low (by omega) hr)) (by norm_num)).trans z) pos.le

theorem prod_adjust (hm : 1 ≤ m) (hr : 2 ≤ r) (j : ℕ) (hj : j ≤ m) :
    (∏ i ∈ range j, (1+adjust m r i)) ≤ (m:ℝ)*r / ((m:ℝ)*r-j) := by
  have p : 0 < (m:ℝ)*r := by positivity
  induction j with
  | zero => simp [p.ne']
  | succ j ih =>
    have a := denom hm hr (show j < m by omega)
    have b : 0 < (m:ℝ)*r-j := by linarith
    have c : 1+adjust m r j ≤ ((m:ℝ)*r-j)/((m:ℝ)*r-(j+1)) := by
      rw [adjust,← le_sub_iff_add_le',div_sub_one a.ne',
        div_le_div_iff₀ (mul_pos (by positivity) a) a]
      have h : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
      linarith only [mul_le_mul_of_nonneg_right h a.le,a]
    rw [prod_range_succ,Nat.cast_succ]
    have h : 0 ≤ adjust m r j := div_nonneg (by positivity) (mul_pos (by positivity) a).le
    exact (mul_le_mul (ih (by omega)) c (add_nonneg zero_le_one h) (by positivity)).trans_eq
      (by field_simp)

theorem inv_tail (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r ≤ power m * ((r:ℝ)/(r-1)) := by
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b : (m:ℝ)*r/(m*r-m) = (r:ℝ)/(r-1) := by
    rw [show (m:ℝ)*r-m=m*(r-1) by ring,mul_div_mul_left _ _ (by positivity)]
  rw [by_marks hm hr]
  calc
    _ = ∏ i ∈ range m, ((1+1/(m:ℝ)) * (1+adjust m r i)) :=
      prod_congr rfl fun i hi => factor hm hr (mem_range.mp hi)
    _ = power m * ∏ i ∈ range m, (1+adjust m r i) := by rw [prod_mul_distrib,prod_const,card_range,power]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((prod_adjust hm hr m le_rfl).trans_eq b) (power_pos m).le

theorem tail (hk : 2 ≤ m) (hr : 2 ≤ r) :
    (1-1/(r:ℝ)) * (32/87) ≤ lowWeight m r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have w : 1 ≤ k := by omega
  have t : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have s : 1/lowWeight (k+1) r ≤ 87/32 * ((r:ℝ)/(r-1)) := by
    rw [inv_b hk hr]
    exact ((sub_le_self _ (by positivity)).trans (inv_tail w hr)).trans
      (mul_le_mul_of_nonneg_right (power_upper w) (by positivity))
  have p := low_pos hk hr
  field_simp at s ⊢
  linarith only [s]

end Erdos1020.Slice.Weights
end
end FileWeightSharp

/- Erdos1020General/WeightFour.lean -/
section FileWeightFour
/-! Exact expressions for the two weights at the four-row step. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {r : ℕ}

theorem three_eq (j : ℕ) :
    lowWeight 3 (3+j) = (4*(j:ℝ)+10)/(9*j+23) := by
  apply inv_injective
  rw [← one_div,inv_b (by decide) (by omega),by_marks (m := 2) (by decide) (by omega)]
  norm_num [ratioM,prod_range_succ]
  ring_nf
  field_simp
  ring

theorem four_eq (j : ℕ) :
    lowWeight 4 (3+j) =
      (27*(j:ℝ)^2+135*j+168)/(64*(j:ℝ)^2+325*j+411) := by
  apply inv_injective
  rw [← one_div,inv_b (by decide) (by omega),by_marks (m := 3) (by decide) (by omega)]
  norm_num [ratioM,prod_range_succ]
  ring_nf
  field_simp
  ring

theorem four_bounds (hr : 3 ≤ r) :
    3/7 ≤ lowWeight 3 r ∧ lowWeight 3 r ≤ 4/9 ∧
    39/100 ≤ lowWeight 4 r ∧ 21/1000 ≤ lowWeight 3 r - lowWeight 4 r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [three_eq,four_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;>
    apply sub_nonneg.mp <;> ring_nf <;> positivity

end Erdos1020.Slice.Weights
end
end FileWeightFour

/- Erdos1020General/CertStrip.lean -/
section FileCertStrip
/-! Cover reciprocal integer arguments by closed rational intervals.
An interval ending the list must reach zero. All comparisons are on
natural numbers, with the positive denominators cleared. -/

namespace Erdos1020.Domains

structure Fraction where
  num : ℕ
  den : ℕ
  deriving Repr

def Fraction.below (a : Fraction) (n : ℕ) := a.num * n ≤ a.den
def Fraction.above (a : Fraction) (n : ℕ) := a.den ≤ a.num * n

theorem Fraction.up {a : Fraction} {m n : ℕ} (h : a.above m) (le : m ≤ n) : a.above n :=
  Nat.le_trans h (Nat.mul_le_mul_left _ le)

theorem Fraction.down {a : Fraction} {m n : ℕ} (h : a.below n) (le : m ≤ n) : a.below m :=
  Nat.le_trans (Nat.mul_le_mul_left _ le) h

structure Segment where
  lo : Fraction
  hi : Fraction
  last : ℕ
  deriving Repr

def Segment.holds (s : Segment) (n : ℕ) := s.lo.below n ∧ s.hi.above n

def valid : ℕ → List Segment → Bool
  | _, [] => false
  | n, s :: rest =>
    decide (0 < s.lo.den ∧ 0 < s.hi.den ∧ s.hi.den ≤ s.hi.num * n) &&
    if s.last == 0 then s.lo.num == 0 && rest.isEmpty
    else decide (n ≤ s.last ∧ s.lo.num * s.last ≤ s.lo.den) && valid (s.last+1) rest

theorem reaches {s : List Segment} {start n : ℕ} (checked : valid start s = true)
    (le : start ≤ n) : ∃ t ∈ s, t.holds n := by
  induction s generalizing start with
  | nil => simp [valid] at checked
  | cons t s ih =>
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at checked
    have right := Fraction.up (a := t.hi) checked.1.2.2 le
    have v := checked.2
    split at v
    · simp only [Bool.and_eq_true,beq_iff_eq] at v
      exact ⟨t,List.mem_cons_self,⟨by simp [Fraction.below,v.1],right⟩⟩
    rw [Bool.and_eq_true,decide_eq_true_eq] at v
    by_cases h : n ≤ t.last
    · exact ⟨t,List.mem_cons_self,⟨Fraction.down (a := t.lo) v.1.2 h,right⟩⟩
    obtain ⟨u,mem,hu⟩ := ih v.2 (by omega)
    exact ⟨u,List.mem_cons_of_mem _ mem,hu⟩

def strips : ℕ → ℕ → List (List Segment) → Bool
  | _, 0, [] => true
  | cut, n+1, l :: ls => valid cut l && strips cut n ls
  | _, _, _ => false

def EachLine (P : ℕ → ℕ → Prop) (start : ℕ) (rows : List (List Segment)) : Prop :=
  ∀ i s, rows[i]? = some s → ∀ t ∈ s, ∀ n : ℕ, t.holds n → P (start+i) n

theorem all_strips {rows : List (List Segment)} {cut start count i n : ℕ}
    (checked : strips cut count rows = true) {P : ℕ → ℕ → Prop}
    (h : EachLine P start rows) (hi : start ≤ i) (limit : i < start+count) (hn : cut ≤ n) :
    P i n := by
  have pick : ∀ j, j < count → ∃ s, rows[j]? = some s ∧ valid cut s = true := by
    clear hi limit h
    induction rows generalizing count with
    | nil =>
      cases count <;> simp [strips] at checked ⊢
    | cons l ls ih =>
      cases count with
      | zero => simp
      | succ count =>
        rw [strips,Bool.and_eq_true] at checked
        rintro (_|j) hj
        · exact ⟨l,rfl,checked.1⟩
        exact ih checked.2 j (by omega)
  obtain ⟨s,e,v⟩ := pick (i-start) (by omega)
  obtain ⟨t,mem,he⟩ := reaches v hn
  simpa only [Nat.add_sub_of_le hi] using h _ _ e t mem n he

end Erdos1020.Domains
end FileCertStrip

/- Erdos1020General/CertMesh.lean -/
section FileCertMesh
/-! A sequence of full vertical and horizontal cuts recovers the
rectangular cover. The closed children always cover the parent.
Bounds for x and y are on 1/(k-1) and 1/r respectively. -/

namespace Erdos1020.Domains

structure Box where
  x0 : Fraction
  x1 : Fraction
  y0 : Fraction
  y1 : Fraction

def Box.holds (b : Box) (m r : ℕ) :=
  b.x0.below m ∧ b.x1.above m ∧ b.y0.below r ∧ b.y1.above r

def corner : Box := ⟨⟨0,1⟩,⟨1,24⟩,⟨0,1⟩,⟨1,24⟩⟩

theorem in_corner {k r : ℕ} (hk : 25 ≤ k) (hr : 24 ≤ r) : corner.holds (k-1) r := by
  simp only [Box.holds,corner,Fraction.below,Fraction.above,Nat.zero_mul,Nat.one_mul]
  omega

inductive Mesh where
  | leaf
  | x (cut : Fraction) (lo hi : Mesh)
  | y (cut : Fraction) (lo hi : Mesh)

namespace Mesh
def size : Mesh → ℕ
  | leaf => 1
  | x _ l h | y _ l h => size l + size h

def valid : Mesh → Bool
  | leaf => true
  | x a l h | y a l h => decide (0 < a.den) && valid l && valid h

def each (P : ℕ → ℕ → Prop) : Mesh → Box → Prop
  | leaf, b => ∀ k r, 25 ≤ k → 24 ≤ r → b.holds (k-1) r → P k r
  | x a l h, b => each P l {b with x1 := a} ∧ each P h {b with x0 := a}
  | y a l h, b => each P l {b with y1 := a} ∧ each P h {b with y0 := a}

theorem cover {P : ℕ → ℕ → Prop} {d : Mesh} {b : Box} {k r : ℕ}
    (hd : each P d b) (hk : 25 ≤ k) (hr : 24 ≤ r) (hb : b.holds (k-1) r) : P k r := by
  induction d generalizing b with
  | leaf => exact hd k r hk hr hb
  | x a l h il ih =>
    obtain ⟨left,right⟩ := hd
    obtain ⟨x0,x1,y0,y1⟩ := hb
    rcases Nat.le_total a.den (a.num*(k-1)) with le | le
    · exact il left ⟨x0,le,y0,y1⟩
    exact ih right ⟨le,x1,y0,y1⟩
  | y a l h il ih =>
    obtain ⟨left,right⟩ := hd
    obtain ⟨x0,x1,y0,y1⟩ := hb
    rcases Nat.le_total a.den (a.num*r) with le | le
    · exact il left ⟨x0,x1,y0,le⟩
    exact ih right ⟨x0,x1,le,y1⟩

end Mesh

structure Plan where
  four : List Segment
  varyingRows : List (List Segment)
  varyingRank : List (List Segment)
  mesh : Mesh

def Plan.valid (p : Plan) : Bool :=
  Domains.valid 24 p.four && strips 24 21 p.varyingRows &&
    strips 24 20 p.varyingRank && p.mesh.valid

def Plan.size (p : Plan) : ℕ :=
  21*21 + p.four.length + (p.varyingRows.map List.length).sum +
    (p.varyingRank.map List.length).sum + p.mesh.size

def Claims (P : ℕ → ℕ → Prop) (p : Plan) :=
  (∀ k r, 4 ≤ k → k ≤ 24 → 3 ≤ r → r ≤ 23 → P k r) ∧
  (∀ t ∈ p.four, ∀ n : ℕ, t.holds n → P 4 n) ∧
  EachLine (fun r m => P (m+1) r) 3 p.varyingRows ∧
  EachLine P 5 p.varyingRank ∧
  Mesh.each P p.mesh corner

theorem Plan.covers {p : Plan} {P : ℕ → ℕ → Prop} (hp : p.valid = true)
    (test : Claims P p) (k r : ℕ) (hk : 4 ≤ k) (hr : 3 ≤ r) : P k r := by
  simp only [Plan.valid,Bool.and_eq_true] at hp
  obtain ⟨g,f,x,y,c⟩ := test
  by_cases a : k ≤ 24
  · by_cases b : r ≤ 23
    · exact g k r hk a hr b
    have big : 24 ≤ r := by omega
    by_cases he : k = 4
    · subst k
      obtain ⟨t,mem,hit⟩ := reaches hp.1.1.1 big
      exact f t mem r hit
    exact all_strips hp.1.2 y (by omega) (by omega) big
  have large : 25 ≤ k := by omega
  by_cases b : r ≤ 23
  · have e := all_strips hp.1.1.2 x hr (by omega) (by omega : 24 ≤ k-1)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using e
  have big : 24 ≤ r := by omega
  exact Mesh.cover c large big (in_corner large big)

end Erdos1020.Domains
end FileCertMesh

/- Erdos1020General/CertLow.lean -/
section FileCertLow
/-! Literal domains of the low certificates.
Generated by notes/chord/exact/domains.py from the saved headers. -/

namespace Erdos1020.Domains

def lowBox0 : Mesh := (.y ⟨1,96⟩ (.x ⟨1,3072⟩ (.y ⟨1,192⟩ .leaf .leaf) (.y ⟨1,192⟩ .leaf .leaf)) (.y ⟨1,64⟩ (.x ⟨1,3072⟩ .leaf .leaf) (.y ⟨7,384⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf))))
def lowBox1 : Mesh := (.x ⟨1,1536⟩ lowBox0 (.y ⟨1,64⟩ (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf)) (.y ⟨7,384⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf))))
def lowBox2 : Mesh := (.y ⟨1,32⟩ (.y ⟨11,384⟩ (.y ⟨5,192⟩ .leaf .leaf) (.y ⟨23,768⟩ .leaf .leaf)) (.y ⟨7,192⟩ (.x ⟨1,3072⟩ .leaf .leaf) (.y ⟨5,128⟩ .leaf .leaf)))
def lowBox3 : Mesh := (.y ⟨1,32⟩ (.y ⟨11,384⟩ (.y ⟨5,192⟩ .leaf .leaf) (.y ⟨23,768⟩ .leaf .leaf)) (.y ⟨7,192⟩ (.y ⟨13,384⟩ .leaf .leaf) (.y ⟨5,128⟩ .leaf .leaf)))
def lowBox4 : Mesh := (.y ⟨7,192⟩ (.y ⟨1,32⟩ .leaf (.y ⟨13,384⟩ .leaf .leaf)) (.y ⟨5,128⟩ (.y ⟨29,768⟩ .leaf .leaf) (.y ⟨31,768⟩ .leaf .leaf)))
def lowBox5 : Mesh := (.y ⟨11,384⟩ (.y ⟨1,48⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,64⟩ .leaf .leaf)) (.y ⟨3,128⟩ .leaf (.y ⟨5,192⟩ .leaf .leaf))) lowBox4)
def lowBox6 : Mesh := (.y ⟨5,192⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf)) (.x ⟨1,256⟩ (.y ⟨1,32⟩ .leaf .leaf) (.y ⟨1,32⟩ .leaf .leaf)))
def lowBox7 : Mesh := (.y ⟨29,768⟩ (.x ⟨1,256⟩ (.y ⟨7,192⟩ .leaf .leaf) (.y ⟨7,192⟩ .leaf .leaf)) (.y ⟨5,128⟩ (.x ⟨1,256⟩ .leaf .leaf) .leaf))
def lowBox8 : Mesh := (.x ⟨1,768⟩ (.y ⟨3,128⟩ lowBox1 (.x ⟨1,1536⟩ lowBox2 lowBox3)) (.x ⟨1,384⟩ lowBox5 (.y ⟨13,384⟩ lowBox6 lowBox7)))
def lowBox9 : Mesh := (.x ⟨1,96⟩ (.x ⟨1,128⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf)) (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf))) (.x ⟨5,384⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf)) (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf))))
def lowBox10 : Mesh := (.x ⟨1,96⟩ (.y ⟨5,128⟩ (.y ⟨7,192⟩ .leaf .leaf) (.y ⟨31,768⟩ .leaf .leaf)) (.x ⟨5,384⟩ .leaf (.x ⟨11,768⟩ .leaf .leaf)))
def lowBox11 : Mesh := (.x ⟨7,768⟩ (.y ⟨7,192⟩ (.x ⟨1,128⟩ (.y ⟨13,384⟩ .leaf .leaf) .leaf) (.x ⟨1,128⟩ (.y ⟨5,128⟩ .leaf .leaf) .leaf)) lowBox10)
def lowBox12 : Mesh := (.x ⟨5,192⟩ (.x ⟨1,48⟩ (.y ⟨1,96⟩ (.x ⟨7,384⟩ .leaf .leaf) .leaf) (.y ⟨1,96⟩ .leaf .leaf)) (.y ⟨1,96⟩ (.x ⟨1,32⟩ .leaf (.x ⟨7,192⟩ .leaf .leaf)) (.x ⟨1,32⟩ .leaf (.x ⟨7,192⟩ .leaf .leaf))))
def lowBox13 : Mesh := (.x ⟨5,192⟩ (.x ⟨1,48⟩ (.y ⟨1,32⟩ .leaf (.y ⟨7,192⟩ .leaf .leaf)) (.y ⟨1,32⟩ .leaf .leaf)) (.y ⟨1,32⟩ (.x ⟨1,32⟩ .leaf (.x ⟨7,192⟩ .leaf .leaf)) (.x ⟨1,32⟩ .leaf (.x ⟨7,192⟩ .leaf .leaf))))

def lowPlan : Plan where
  four := [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨1,26⟩,⟨1,26⟩,26⟩, ⟨⟨1,27⟩,⟨1,27⟩,27⟩,
      ⟨⟨1,28⟩,⟨1,28⟩,28⟩, ⟨⟨1,29⟩,⟨1,29⟩,29⟩, ⟨⟨1,30⟩,⟨1,30⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩,
      ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨1,35⟩,⟨1,35⟩,35⟩,
      ⟨⟨1,36⟩,⟨1,36⟩,36⟩, ⟨⟨1,37⟩,⟨1,37⟩,37⟩, ⟨⟨1,38⟩,⟨1,38⟩,38⟩, ⟨⟨1,39⟩,⟨1,39⟩,39⟩,
      ⟨⟨1,40⟩,⟨1,40⟩,40⟩, ⟨⟨1,41⟩,⟨1,41⟩,41⟩, ⟨⟨1,42⟩,⟨1,42⟩,42⟩, ⟨⟨1,43⟩,⟨1,43⟩,43⟩,
      ⟨⟨1,44⟩,⟨1,44⟩,44⟩, ⟨⟨1,45⟩,⟨1,45⟩,45⟩, ⟨⟨1,46⟩,⟨1,46⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩,
      ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,49⟩,⟨1,49⟩,49⟩, ⟨⟨395,19992⟩,⟨135,6664⟩,50⟩, ⟨⟨1,51⟩,⟨1,51⟩,51⟩,
      ⟨⟨1,52⟩,⟨1,52⟩,52⟩, ⟨⟨841,45760⟩,⟨67,3520⟩,54⟩, ⟨⟨1,55⟩,⟨1,55⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,79⟩,⟨1,79⟩,79⟩, ⟨⟨1283,123872⟩,⟨1549,123872⟩,96⟩, ⟨⟨1,97⟩,⟨1,97⟩,97⟩, ⟨⟨1,98⟩,⟨1,98⟩,98⟩,
      ⟨⟨1,101⟩,⟨1,99⟩,101⟩, ⟨⟨1,102⟩,⟨1,102⟩,102⟩, ⟨⟨109,11424⟩,⟨559,57120⟩,104⟩, ⟨⟨1,105⟩,⟨1,105⟩,105⟩,
      ⟨⟨1,106⟩,⟨1,106⟩,106⟩, ⟨⟨1703,191648⟩,⟨1801,191648⟩,112⟩, ⟨⟨1,113⟩,⟨1,113⟩,113⟩, ⟨⟨1,114⟩,⟨1,114⟩,114⟩,
      ⟨⟨307,40128⟩,⟨349,40128⟩,130⟩, ⟨⟨1,131⟩,⟨1,131⟩,131⟩, ⟨⟨1,132⟩,⟨1,132⟩,132⟩, ⟨⟨1,133⟩,⟨1,133⟩,133⟩,
      ⟨⟨2143,293664⟩,⟨731,97888⟩,137⟩, ⟨⟨1,138⟩,⟨1,138⟩,138⟩, ⟨⟨1,139⟩,⟨1,139⟩,139⟩, ⟨⟨2239,320256⟩,⟨763,106752⟩,143⟩,
      ⟨⟨1,144⟩,⟨1,144⟩,144⟩, ⟨⟨1,145⟩,⟨1,145⟩,145⟩, ⟨⟨1163,171680⟩,⟨1181,171680⟩,147⟩, ⟨⟨1,148⟩,⟨1,148⟩,148⟩,
      ⟨⟨99,15370⟩,⟨311,46110⟩,155⟩, ⟨⟨1,156⟩,⟨1,156⟩,156⟩, ⟨⟨835,132288⟩,⟨65,10176⟩,158⟩, ⟨⟨1,159⟩,⟨1,159⟩,159⟩,
      ⟨⟨1,160⟩,⟨1,160⟩,160⟩, ⟨⟨1,161⟩,⟨1,161⟩,161⟩, ⟨⟨433,84480⟩,⟨313,50688⟩,195⟩, ⟨⟨1,198⟩,⟨1,196⟩,198⟩,
      ⟨⟨1,202⟩,⟨1,199⟩,202⟩, ⟨⟨809,168752⟩,⟨835,168752⟩,208⟩, ⟨⟨1,212⟩,⟨1,209⟩,212⟩, ⟨⟨1,227⟩,⟨1,213⟩,227⟩,
      ⟨⟨1,228⟩,⟨1,228⟩,228⟩, ⟨⟨1219,280896⟩,⟨1229,280896⟩,230⟩, ⟨⟨1,231⟩,⟨1,231⟩,231⟩, ⟨⟨1233,297920⟩,⟨3869,893760⟩,241⟩,
      ⟨⟨1,245⟩,⟨1,242⟩,245⟩, ⟨⟨1,265⟩,⟨1,246⟩,265⟩, ⟨⟨1,266⟩,⟨1,266⟩,266⟩, ⟨⟨533,143640⟩,⟨77,20520⟩,269⟩,
      ⟨⟨1,270⟩,⟨1,270⟩,270⟩, ⟨⟨1081,301112⟩,⟨1115,301112⟩,278⟩, ⟨⟨1,283⟩,⟨1,279⟩,283⟩, ⟨⟨1163,423472⟩,⟨1493,423472⟩,364⟩,
      ⟨⟨1,398⟩,⟨1,365⟩,398⟩, ⟨⟨0,1⟩,⟨1,399⟩,0⟩]
  varyingRows := [
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨13,384⟩,⟨5,128⟩,29⟩, ⟨⟨1,32⟩,⟨1,30⟩,32⟩,
      ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,98⟩,⟨1,66⟩,98⟩, ⟨⟨1,121⟩,⟨1,99⟩,121⟩,
      ⟨⟨1,528⟩,⟨13,1584⟩,528⟩, ⟨⟨0,1⟩,⟨1,529⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨13,384⟩,⟨5,128⟩,29⟩, ⟨⟨1,32⟩,⟨1,30⟩,32⟩,
      ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,51⟩,⟨1,49⟩,51⟩, ⟨⟨4,245⟩,⟨62,3185⟩,61⟩, ⟨⟨1,65⟩,⟨1,62⟩,65⟩,
      ⟨⟨1,98⟩,⟨1,66⟩,98⟩, ⟨⟨1,131⟩,⟨1,99⟩,131⟩, ⟨⟨1,396⟩,⟨1,132⟩,396⟩, ⟨⟨1,423⟩,⟨1,397⟩,423⟩,
      ⟨⟨1,6352⟩,⟨15,6352⟩,6352⟩, ⟨⟨0,1⟩,⟨1,6353⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨17,512⟩,⟨61,1536⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩,
      ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨17,512⟩,⟨61,1536⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩,
      ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨25,768⟩,⟨31,768⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩,
      ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩, ⟨⟨1,98⟩,⟨1,79⟩,98⟩,
      ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨25,768⟩,⟨31,768⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩,
      ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩, ⟨⟨1,98⟩,⟨1,83⟩,98⟩,
      ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨25,768⟩,⟨31,768⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩,
      ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩, ⟨⟨1,98⟩,⟨1,83⟩,98⟩,
      ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨25,768⟩,⟨31,768⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩,
      ⟨⟨1,35⟩,⟨1,33⟩,35⟩, ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩,
      ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩, ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩,
      ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨0,1⟩,⟨1,1593⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩, ⟨⟨0,1⟩,⟨1,25489⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩, ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩,
      ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩, ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩,
      ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩,
      ⟨⟨0,1⟩,⟨1,25489⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩, ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩,
      ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩, ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩,
      ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩, ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩,
      ⟨⟨0,1⟩,⟨1,25489⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩, ⟨⟨0,1⟩,⟨1,25489⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩, ⟨⟨0,1⟩,⟨1,25489⟩,0⟩],
    [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨49,1536⟩,⟨21,512⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩,
      ⟨⟨49,2112⟩,⟨59,2112⟩,43⟩, ⟨⟨1,48⟩,⟨1,44⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨1,227⟩,⟨1,199⟩,227⟩, ⟨⟨1,1592⟩,⟨7,1592⟩,1592⟩,
      ⟨⟨1,1699⟩,⟨1,1593⟩,1699⟩, ⟨⟨1,25488⟩,⟨5,8496⟩,25488⟩, ⟨⟨0,1⟩,⟨1,25489⟩,0⟩]]
  varyingRank := [
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,98⟩,⟨1,49⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,98⟩,⟨1,49⟩,98⟩, ⟨⟨1,131⟩,⟨1,99⟩,131⟩, ⟨⟨1,396⟩,⟨1,132⟩,396⟩,
      ⟨⟨0,1⟩,⟨1,397⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,98⟩,⟨1,49⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,98⟩,⟨1,49⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,98⟩,⟨1,49⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩]]
  mesh := (.x ⟨1,192⟩ lowBox8 (.x ⟨1,64⟩ (.y ⟨1,32⟩ lowBox9 lowBox11) (.y ⟨1,48⟩ lowBox12 lowBox13)))

set_option maxHeartbeats 800000 in
theorem low_valid : lowPlan.valid = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem low_size : lowPlan.size = 982 := by decide +kernel

theorem low_covers {P : ℕ → ℕ → Prop} (h : Claims P lowPlan) :
    ∀ k r : ℕ, 4 ≤ k → 3 ≤ r → P k r := Plan.covers low_valid h

end Erdos1020.Domains
end FileCertLow

/- Erdos1020General/CertHigh.lean -/
section FileCertHigh
/-! Literal domains of the high certificates.
Generated by notes/chord/exact/domains.py from the saved headers. -/

namespace Erdos1020.Domains

def highBox0 : Mesh := (.x ⟨1,192⟩ (.y ⟨1,32⟩ .leaf (.x ⟨1,384⟩ (.y ⟨7,192⟩ .leaf (.x ⟨1,768⟩ .leaf .leaf)) .leaf)) (.y ⟨1,32⟩ .leaf .leaf))
def highBox1 : Mesh := (.y ⟨5,192⟩ (.y ⟨1,96⟩ (.x ⟨1,192⟩ .leaf .leaf) (.y ⟨1,48⟩ (.x ⟨1,192⟩ .leaf (.y ⟨1,64⟩ .leaf .leaf)) .leaf)) highBox0)
def highBox2 : Mesh := (.x ⟨1,32⟩ (.x ⟨1,48⟩ (.y ⟨1,96⟩ .leaf .leaf) (.y ⟨1,96⟩ .leaf .leaf)) (.y ⟨1,96⟩ .leaf (.y ⟨1,64⟩ .leaf .leaf)))
def highBox3 : Mesh := (.y ⟨1,48⟩ highBox2 (.y ⟨1,32⟩ (.x ⟨1,48⟩ .leaf (.x ⟨1,32⟩ .leaf .leaf)) (.x ⟨1,48⟩ .leaf (.x ⟨1,32⟩ .leaf .leaf))))

def highPlan : Plan where
  four := [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨5,128⟩,⟨205,4992⟩,25⟩, ⟨⟨1,26⟩,⟨1,26⟩,26⟩, ⟨⟨9,256⟩,⟨29,768⟩,28⟩,
      ⟨⟨1,29⟩,⟨1,29⟩,29⟩, ⟨⟨479,14848⟩,⟨497,14848⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩,
      ⟨⟨1,37⟩,⟨1,33⟩,37⟩, ⟨⟨103,4224⟩,⟨113,4224⟩,41⟩, ⟨⟨1,42⟩,⟨1,42⟩,42⟩, ⟨⟨1,43⟩,⟨1,43⟩,43⟩,
      ⟨⟨29,1344⟩,⟨31,1344⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩, ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩,
      ⟨⟨39,2842⟩,⟨155,8526⟩,72⟩, ⟨⟨1,87⟩,⟨1,73⟩,87⟩, ⟨⟨1,112⟩,⟨9,784⟩,112⟩, ⟨⟨0,1⟩,⟨1,113⟩,0⟩]
  varyingRows := [
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨181,8448⟩,⟨251,8448⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩,
      ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,61⟩,⟨1,49⟩,61⟩, ⟨⟨45,3136⟩,⟨51,3136⟩,69⟩, ⟨⟨1,98⟩,⟨1,70⟩,98⟩,
      ⟨⟨1,105⟩,⟨1,99⟩,105⟩, ⟨⟨1,1584⟩,⟨5,528⟩,1584⟩, ⟨⟨0,1⟩,⟨1,1585⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,58⟩,⟨1,49⟩,58⟩, ⟨⟨3,224⟩,⟨27,1568⟩,74⟩,
      ⟨⟨1,98⟩,⟨1,75⟩,98⟩, ⟨⟨1,158⟩,⟨1,99⟩,158⟩, ⟨⟨1,264⟩,⟨5,792⟩,264⟩, ⟨⟨1,282⟩,⟨1,265⟩,282⟩,
      ⟨⟨1,4240⟩,⟨3,848⟩,4240⟩, ⟨⟨0,1⟩,⟨1,4241⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,103⟩,⟨1,99⟩,103⟩, ⟨⟨851,125136⟩,⟨1205,125136⟩,147⟩, ⟨⟨1,158⟩,⟨1,148⟩,158⟩,
      ⟨⟨1,264⟩,⟨5,792⟩,264⟩, ⟨⟨0,1⟩,⟨1,265⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,121⟩,⟨1,99⟩,121⟩, ⟨⟨1,528⟩,⟨13,1584⟩,528⟩, ⟨⟨1,705⟩,⟨1,529⟩,705⟩,
      ⟨⟨1,2116⟩,⟨3,2116⟩,2116⟩, ⟨⟨0,1⟩,⟨1,2117⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,131⟩,⟨1,99⟩,131⟩, ⟨⟨1,396⟩,⟨1,132⟩,396⟩, ⟨⟨0,1⟩,⟨1,397⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,104⟩,⟨1,99⟩,104⟩, ⟨⟨31,4950⟩,⟨331,34650⟩,159⟩, ⟨⟨1,175⟩,⟨1,160⟩,175⟩,
      ⟨⟨7,1584⟩,⟨1,176⟩,226⟩, ⟨⟨0,1⟩,⟨1,227⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,158⟩,⟨1,99⟩,158⟩, ⟨⟨1,264⟩,⟨5,792⟩,264⟩, ⟨⟨0,1⟩,⟨1,265⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨0,1⟩,⟨1,99⟩,0⟩]]
  varyingRank := [
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨0,1⟩,⟨1,49⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨1,966⟩,⟨1,785⟩,966⟩,
      ⟨⟨3,12560⟩,⟨13,12560⟩,4186⟩, ⟨⟨0,1⟩,⟨1,4187⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨0,1⟩,⟨1,49⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨0,1⟩,⟨1,49⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨1,571⟩,⟨1,393⟩,571⟩,
      ⟨⟨5,6288⟩,⟨11,6288⟩,1257⟩, ⟨⟨0,1⟩,⟨1,1258⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,268⟩,⟨1,262⟩,268⟩,
      ⟨⟨4349,1756448⟩,⟨6547,1756448⟩,403⟩, ⟨⟨1,419⟩,⟨1,404⟩,419⟩, ⟨⟨3,2096⟩,⟨5,2096⟩,698⟩, ⟨⟨1,1118⟩,⟨1,699⟩,1118⟩,
      ⟨⟨1,1864⟩,⟨5,5592⟩,1864⟩, ⟨⟨0,1⟩,⟨1,1865⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,196⟩,⟨3,196⟩,196⟩, ⟨⟨1,262⟩,⟨1,197⟩,262⟩,
      ⟨⟨1,788⟩,⟨3,788⟩,788⟩, ⟨⟨0,1⟩,⟨1,789⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,71⟩,⟨1,49⟩,71⟩, ⟨⟨5,784⟩,⟨11,784⟩,156⟩, ⟨⟨1,228⟩,⟨1,157⟩,228⟩,
      ⟨⟨5,2512⟩,⟨11,2512⟩,502⟩, ⟨⟨1,804⟩,⟨1,503⟩,804⟩, ⟨⟨3,4024⟩,⟨5,4024⟩,1341⟩, ⟨⟨0,1⟩,⟨1,1342⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,78⟩,⟨1,49⟩,78⟩, ⟨⟨3,392⟩,⟨5,392⟩,130⟩, ⟨⟨1,161⟩,⟨1,131⟩,161⟩,
      ⟨⟨3,2096⟩,⟨13,2096⟩,698⟩, ⟨⟨1,860⟩,⟨1,699⟩,860⟩, ⟨⟨1,3728⟩,⟨13,11184⟩,3728⟩, ⟨⟨0,1⟩,⟨1,3729⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,78⟩,⟨1,49⟩,78⟩, ⟨⟨3,392⟩,⟨5,392⟩,130⟩, ⟨⟨1,174⟩,⟨1,131⟩,174⟩,
      ⟨⟨1,524⟩,⟨3,524⟩,524⟩, ⟨⟨1,559⟩,⟨1,525⟩,559⟩, ⟨⟨1,8400⟩,⟨1,560⟩,8400⟩, ⟨⟨0,1⟩,⟨1,8401⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,49⟩,⟨1,49⟩,49⟩, ⟨⟨1,50⟩,⟨1,50⟩,50⟩, ⟨⟨271,20384⟩,⟨1219,61152⟩,75⟩,
      ⟨⟨1,78⟩,⟨1,76⟩,78⟩, ⟨⟨3,392⟩,⟨5,392⟩,130⟩, ⟨⟨1,161⟩,⟨1,131⟩,161⟩, ⟨⟨3,2096⟩,⟨13,2096⟩,698⟩,
      ⟨⟨0,1⟩,⟨1,699⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,51⟩,⟨1,49⟩,51⟩, ⟨⟨421,30576⟩,⟨85,4368⟩,72⟩, ⟨⟨1,78⟩,⟨1,73⟩,78⟩,
      ⟨⟨3,392⟩,⟨5,392⟩,130⟩, ⟨⟨1,149⟩,⟨1,131⟩,149⟩, ⟨⟨1,1048⟩,⟨7,1048⟩,1048⟩, ⟨⟨0,1⟩,⟨1,1049⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨883,64288⟩,⟨1213,64288⟩,72⟩, ⟨⟨1,82⟩,⟨1,73⟩,82⟩,
      ⟨⟨13,1568⟩,⟨19,1568⟩,120⟩, ⟨⟨1,148⟩,⟨1,121⟩,148⟩, ⟨⟨3,1936⟩,⟨13,1936⟩,645⟩, ⟨⟨0,1⟩,⟨1,646⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨883,64288⟩,⟨1213,64288⟩,72⟩, ⟨⟨1,82⟩,⟨1,73⟩,82⟩,
      ⟨⟨13,1568⟩,⟨19,1568⟩,120⟩, ⟨⟨1,161⟩,⟨1,121⟩,161⟩, ⟨⟨1,484⟩,⟨3,484⟩,484⟩, ⟨⟨1,517⟩,⟨1,485⟩,517⟩,
      ⟨⟨1,7760⟩,⟨3,1552⟩,7760⟩, ⟨⟨0,1⟩,⟨1,7761⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨229,16072⟩,⟨295,16072⟩,70⟩, ⟨⟨1,82⟩,⟨1,71⟩,82⟩,
      ⟨⟨13,1568⟩,⟨19,1568⟩,120⟩, ⟨⟨1,175⟩,⟨1,121⟩,175⟩, ⟨⟨5,1936⟩,⟨1,176⟩,387⟩, ⟨⟨1,564⟩,⟨1,388⟩,564⟩,
      ⟨⟨5,6208⟩,⟨11,6208⟩,1241⟩, ⟨⟨0,1⟩,⟨1,1242⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨229,16072⟩,⟨295,16072⟩,70⟩, ⟨⟨1,82⟩,⟨1,71⟩,82⟩,
      ⟨⟨13,1568⟩,⟨19,1568⟩,120⟩, ⟨⟨1,193⟩,⟨1,121⟩,193⟩, ⟨⟨3,968⟩,⟨5,968⟩,322⟩, ⟨⟨0,1⟩,⟨1,323⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,56⟩,⟨1,49⟩,56⟩, ⟨⟨487,34104⟩,⟨601,34104⟩,70⟩, ⟨⟨1,87⟩,⟨1,71⟩,87⟩,
      ⟨⟨1,112⟩,⟨9,784⟩,112⟩, ⟨⟨1,150⟩,⟨1,113⟩,150⟩, ⟨⟨1,452⟩,⟨3,452⟩,452⟩, ⟨⟨1,658⟩,⟨1,453⟩,658⟩,
      ⟨⟨5,7248⟩,⟨11,7248⟩,1449⟩, ⟨⟨0,1⟩,⟨1,1450⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,56⟩,⟨1,49⟩,56⟩, ⟨⟨487,34104⟩,⟨601,34104⟩,70⟩, ⟨⟨1,87⟩,⟨1,71⟩,87⟩,
      ⟨⟨1,112⟩,⟨9,784⟩,112⟩, ⟨⟨1,164⟩,⟨1,113⟩,164⟩, ⟨⟨5,1808⟩,⟨11,1808⟩,361⟩, ⟨⟨1,526⟩,⟨1,362⟩,526⟩,
      ⟨⟨5,5792⟩,⟨11,5792⟩,1158⟩, ⟨⟨0,1⟩,⟨1,1159⟩,0⟩]]
  mesh := (.x ⟨1,96⟩ highBox1 highBox3)

set_option maxHeartbeats 800000 in
theorem high_valid : highPlan.valid = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem high_size : highPlan.size = 781 := by decide +kernel

theorem high_covers {P : ℕ → ℕ → Prop} (h : Claims P highPlan) :
    ∀ k r : ℕ, 4 ≤ k → 3 ≤ r → P k r := Plan.covers high_valid h

end Erdos1020.Domains
end FileCertHigh

/- Erdos1020General/CertMiddle.lean -/
section FileCertMiddle
/-! Literal domains of the middle certificates.
Generated by notes/chord/exact/domains.py from the saved headers. -/

namespace Erdos1020.Domains

def middleBox0 : Mesh := (.x ⟨1,1536⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ (.x ⟨1,3072⟩ .leaf .leaf) .leaf)) (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf)))
def middleBox1 : Mesh := (.y ⟨1,32⟩ middleBox0 (.y ⟨7,192⟩ (.x ⟨1,3072⟩ .leaf (.x ⟨1,1536⟩ .leaf .leaf)) (.x ⟨1,3072⟩ .leaf (.x ⟨1,1536⟩ .leaf .leaf))))
def middleBox2 : Mesh := (.x ⟨1,384⟩ (.y ⟨1,48⟩ (.y ⟨1,96⟩ .leaf .leaf) (.y ⟨5,192⟩ .leaf (.y ⟨1,32⟩ .leaf .leaf))) (.y ⟨1,48⟩ (.y ⟨1,96⟩ .leaf .leaf) (.y ⟨5,192⟩ .leaf (.y ⟨1,32⟩ .leaf .leaf))))
def middleBox3 : Mesh := (.y ⟨11,384⟩ (.y ⟨5,192⟩ .leaf (.x ⟨5,768⟩ (.y ⟨7,256⟩ .leaf .leaf) .leaf)) (.x ⟨5,768⟩ .leaf (.y ⟨23,768⟩ .leaf .leaf)))
def middleBox4 : Mesh := (.x ⟨5,384⟩ (.y ⟨1,48⟩ (.y ⟨1,96⟩ .leaf .leaf) (.y ⟨1,32⟩ .leaf .leaf)) (.y ⟨1,48⟩ (.y ⟨1,96⟩ .leaf .leaf) (.y ⟨1,32⟩ .leaf .leaf)))
def middleBox5 : Mesh := (.x ⟨1,192⟩ (.x ⟨1,768⟩ middleBox1 middleBox2) (.x ⟨1,96⟩ (.y ⟨1,48⟩ (.y ⟨1,96⟩ .leaf .leaf) (.y ⟨1,32⟩ (.x ⟨1,128⟩ middleBox3 .leaf) .leaf)) middleBox4))
def middleBox6 : Mesh := (.y ⟨1,32⟩ (.y ⟨1,96⟩ (.x ⟨7,384⟩ .leaf .leaf) (.y ⟨1,48⟩ .leaf .leaf)) (.y ⟨7,192⟩ (.x ⟨7,384⟩ (.y ⟨13,384⟩ .leaf (.x ⟨13,768⟩ (.y ⟨9,256⟩ .leaf .leaf) .leaf)) .leaf) .leaf))
def middleBox7 : Mesh := (.x ⟨3,128⟩ (.y ⟨5,128⟩ (.x ⟨17,768⟩ (.y ⟨29,768⟩ .leaf .leaf) .leaf) .leaf) (.y ⟨31,768⟩ (.y ⟨5,128⟩ .leaf .leaf) (.x ⟨19,768⟩ .leaf .leaf)))
def middleBox8 : Mesh := (.x ⟨1,32⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf)) (.x ⟨7,192⟩ (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf)) (.y ⟨1,96⟩ .leaf (.y ⟨1,48⟩ .leaf .leaf))))
def middleBox9 : Mesh := (.y ⟨7,192⟩ .leaf (.x ⟨11,384⟩ (.y ⟨31,768⟩ (.y ⟨5,128⟩ .leaf (.x ⟨7,256⟩ .leaf .leaf)) (.x ⟨7,256⟩ .leaf .leaf)) .leaf))
def middleBox10 : Mesh := (.x ⟨5,192⟩ (.x ⟨1,48⟩ middleBox6 (.y ⟨7,192⟩ (.y ⟨1,48⟩ (.y ⟨1,96⟩ .leaf .leaf) (.y ⟨1,32⟩ .leaf .leaf)) middleBox7)) (.y ⟨1,32⟩ middleBox8 (.x ⟨1,32⟩ middleBox9 (.x ⟨7,192⟩ .leaf .leaf))))

def middlePlan : Plan where
  four := [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨33,832⟩,⟨101,2496⟩,25⟩, ⟨⟨1,26⟩,⟨1,26⟩,26⟩, ⟨⟨109,3072⟩,⟨115,3072⟩,28⟩,
      ⟨⟨1,29⟩,⟨1,29⟩,29⟩, ⟨⟨1,30⟩,⟨1,30⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨1,32⟩,⟨1,32⟩,32⟩,
      ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨93,3344⟩,⟨289,10032⟩,35⟩, ⟨⟨1,36⟩,⟨1,36⟩,36⟩,
      ⟨⟨31,1152⟩,⟨595,21888⟩,37⟩, ⟨⟨1,38⟩,⟨1,38⟩,38⟩, ⟨⟨211,8448⟩,⟨221,8448⟩,40⟩, ⟨⟨1,41⟩,⟨1,41⟩,41⟩,
      ⟨⟨1,42⟩,⟨1,42⟩,42⟩, ⟨⟨57,2624⟩,⟨185,7872⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩, ⟨⟨1,48⟩,⟨1,48⟩,48⟩,
      ⟨⟨1,49⟩,⟨1,49⟩,49⟩, ⟨⟨50,2597⟩,⟨52,2597⟩,51⟩, ⟨⟨1,52⟩,⟨1,52⟩,52⟩, ⟨⟨1,53⟩,⟨1,53⟩,53⟩,
      ⟨⟨431,24304⟩,⟨457,24304⟩,56⟩, ⟨⟨1,57⟩,⟨1,57⟩,57⟩, ⟨⟨1,58⟩,⟨1,58⟩,58⟩, ⟨⟨233,14136⟩,⟨81,4712⟩,60⟩,
      ⟨⟨1,61⟩,⟨1,61⟩,61⟩, ⟨⟨1,62⟩,⟨1,62⟩,62⟩, ⟨⟨23,1568⟩,⟨25,1568⟩,68⟩, ⟨⟨1,69⟩,⟨1,69⟩,69⟩,
      ⟨⟨31,2208⟩,⟨95,6624⟩,71⟩, ⟨⟨1,72⟩,⟨1,72⟩,72⟩, ⟨⟨193,14352⟩,⟨199,14352⟩,74⟩, ⟨⟨1,75⟩,⟨1,75⟩,75⟩,
      ⟨⟨67,5200⟩,⟨69,5200⟩,77⟩, ⟨⟨1,78⟩,⟨1,78⟩,78⟩, ⟨⟨2585,216384⟩,⟨2759,216384⟩,83⟩, ⟨⟨1,84⟩,⟨1,84⟩,84⟩,
      ⟨⟨1,85⟩,⟨1,85⟩,85⟩, ⟨⟨57,4928⟩,⟨173,14784⟩,86⟩, ⟨⟨1,87⟩,⟨1,87⟩,87⟩, ⟨⟨1,88⟩,⟨1,88⟩,88⟩,
      ⟨⟨17,1568⟩,⟨53,4704⟩,92⟩, ⟨⟨1,93⟩,⟨1,93⟩,93⟩, ⟨⟨1,94⟩,⟨1,94⟩,94⟩, ⟨⟨377,36456⟩,⟨129,12152⟩,96⟩,
      ⟨⟨1,97⟩,⟨1,97⟩,97⟩, ⟨⟨1,98⟩,⟨1,98⟩,98⟩, ⟨⟨1,102⟩,⟨1,99⟩,102⟩, ⟨⟨1649,177408⟩,⟨157,16128⟩,107⟩,
      ⟨⟨1,108⟩,⟨1,108⟩,108⟩, ⟨⟨433,48384⟩,⟨149,16128⟩,111⟩, ⟨⟨1,112⟩,⟨1,112⟩,112⟩, ⟨⟨1879,250272⟩,⟨203,22752⟩,133⟩,
      ⟨⟨1,134⟩,⟨1,134⟩,134⟩, ⟨⟨1077,149008⟩,⟨1107,149008⟩,138⟩, ⟨⟨1,139⟩,⟨1,139⟩,139⟩, ⟨⟨35,5293⟩,⟨38,5293⟩,151⟩,
      ⟨⟨1,158⟩,⟨1,152⟩,158⟩, ⟨⟨1,264⟩,⟨5,792⟩,264⟩, ⟨⟨1,267⟩,⟨1,265⟩,267⟩, ⟨⟨153,43460⟩,⟨1137,304220⟩,284⟩,
      ⟨⟨1,287⟩,⟨1,285⟩,287⟩, ⟨⟨59,20405⟩,⟨71,20405⟩,345⟩, ⟨⟨1,385⟩,⟨1,346⟩,385⟩, ⟨⟨1,848⟩,⟨11,4240⟩,848⟩,
      ⟨⟨1,1234⟩,⟨1,849⟩,1234⟩, ⟨⟨5,13584⟩,⟨11,13584⟩,2716⟩, ⟨⟨0,1⟩,⟨1,2717⟩,0⟩]
  varyingRows := [
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨181,8448⟩,⟨251,8448⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩,
      ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,61⟩,⟨1,49⟩,61⟩, ⟨⟨45,3136⟩,⟨51,3136⟩,69⟩, ⟨⟨1,98⟩,⟨1,70⟩,98⟩,
      ⟨⟨1,198⟩,⟨1,99⟩,198⟩, ⟨⟨0,1⟩,⟨1,199⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,35⟩,⟨1,33⟩,35⟩, ⟨⟨191,8448⟩,⟨241,8448⟩,44⟩, ⟨⟨1,48⟩,⟨1,45⟩,48⟩,
      ⟨⟨1,62⟩,⟨1,49⟩,62⟩, ⟨⟨23,1568⟩,⟨25,1568⟩,68⟩, ⟨⟨1,98⟩,⟨1,69⟩,98⟩, ⟨⟨1,158⟩,⟨1,99⟩,158⟩,
      ⟨⟨1,264⟩,⟨5,792⟩,264⟩, ⟨⟨1,282⟩,⟨1,265⟩,282⟩, ⟨⟨1,4240⟩,⟨3,848⟩,4240⟩, ⟨⟨0,1⟩,⟨1,4241⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨31,1408⟩,⟨41,1408⟩,45⟩,
      ⟨⟨1,48⟩,⟨1,46⟩,48⟩, ⟨⟨1,61⟩,⟨1,49⟩,61⟩, ⟨⟨45,3136⟩,⟨51,3136⟩,69⟩, ⟨⟨1,98⟩,⟨1,70⟩,98⟩,
      ⟨⟨1,121⟩,⟨1,99⟩,121⟩, ⟨⟨1,528⟩,⟨13,1584⟩,528⟩, ⟨⟨1,604⟩,⟨1,529⟩,604⟩, ⟨⟨1,4232⟩,⟨7,4232⟩,4232⟩,
      ⟨⟨0,1⟩,⟨1,4233⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨181,8448⟩,⟨251,8448⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩,
      ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩, ⟨⟨1,98⟩,⟨1,72⟩,98⟩,
      ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,906⟩,⟨1,793⟩,906⟩, ⟨⟨1,6344⟩,⟨7,6344⟩,6344⟩,
      ⟨⟨1,6549⟩,⟨1,6345⟩,6549⟩, ⟨⟨17,203040⟩,⟨31,203040⟩,11943⟩, ⟨⟨1,11988⟩,⟨1,11944⟩,11988⟩, ⟨⟨6395,80836992⟩,⟨101147,1212554880⟩,12640⟩,
      ⟨⟨1,12690⟩,⟨1,12641⟩,12690⟩, ⟨⟨0,1⟩,⟨1,12691⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,121⟩,⟨1,99⟩,121⟩, ⟨⟨1,528⟩,⟨13,1584⟩,528⟩, ⟨⟨1,651⟩,⟨1,529⟩,651⟩,
      ⟨⟨3,8464⟩,⟨13,8464⟩,2821⟩, ⟨⟨0,1⟩,⟨1,2822⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,121⟩,⟨1,99⟩,121⟩, ⟨⟨1,528⟩,⟨13,1584⟩,528⟩, ⟨⟨1,651⟩,⟨1,529⟩,651⟩,
      ⟨⟨3,8464⟩,⟨13,8464⟩,2821⟩, ⟨⟨0,1⟩,⟨1,2822⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,121⟩,⟨1,99⟩,121⟩, ⟨⟨1,528⟩,⟨13,1584⟩,528⟩, ⟨⟨1,651⟩,⟨1,529⟩,651⟩,
      ⟨⟨3,8464⟩,⟨13,8464⟩,2821⟩, ⟨⟨0,1⟩,⟨1,2822⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,121⟩,⟨1,99⟩,121⟩, ⟨⟨1,528⟩,⟨13,1584⟩,528⟩, ⟨⟨1,651⟩,⟨1,529⟩,651⟩,
      ⟨⟨3,8464⟩,⟨13,8464⟩,2821⟩, ⟨⟨0,1⟩,⟨1,2822⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,121⟩,⟨1,99⟩,121⟩, ⟨⟨1,528⟩,⟨13,1584⟩,528⟩, ⟨⟨1,651⟩,⟨1,529⟩,651⟩,
      ⟨⟨3,8464⟩,⟨13,8464⟩,2821⟩, ⟨⟨0,1⟩,⟨1,2822⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,121⟩,⟨1,99⟩,121⟩, ⟨⟨1,528⟩,⟨13,1584⟩,528⟩, ⟨⟨1,651⟩,⟨1,529⟩,651⟩,
      ⟨⟨3,8464⟩,⟨13,8464⟩,2821⟩, ⟨⟨0,1⟩,⟨1,2822⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,975⟩,⟨1,793⟩,975⟩,
      ⟨⟨3,12688⟩,⟨1,976⟩,4229⟩, ⟨⟨0,1⟩,⟨1,4230⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,906⟩,⟨1,793⟩,906⟩,
      ⟨⟨1,6344⟩,⟨7,6344⟩,6344⟩, ⟨⟨0,1⟩,⟨1,6345⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,906⟩,⟨1,793⟩,906⟩,
      ⟨⟨1,6344⟩,⟨7,6344⟩,6344⟩, ⟨⟨1,10151⟩,⟨1,6345⟩,10151⟩, ⟨⟨1,16920⟩,⟨1,10152⟩,16920⟩, ⟨⟨0,1⟩,⟨1,16921⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,906⟩,⟨1,793⟩,906⟩,
      ⟨⟨1,6344⟩,⟨7,6344⟩,6344⟩, ⟨⟨1,8459⟩,⟨1,6345⟩,8459⟩, ⟨⟨1,25380⟩,⟨1,8460⟩,25380⟩, ⟨⟨0,1⟩,⟨1,25381⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,906⟩,⟨1,793⟩,906⟩,
      ⟨⟨1,6344⟩,⟨7,6344⟩,6344⟩, ⟨⟨1,7251⟩,⟨1,6345⟩,7251⟩, ⟨⟨1,50760⟩,⟨7,50760⟩,50760⟩, ⟨⟨0,1⟩,⟨1,50761⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,906⟩,⟨1,793⟩,906⟩,
      ⟨⟨1,6344⟩,⟨7,6344⟩,6344⟩, ⟨⟨1,7251⟩,⟨1,6345⟩,7251⟩, ⟨⟨1,50760⟩,⟨7,50760⟩,50760⟩, ⟨⟨1,62475⟩,⟨1,50761⟩,62475⟩,
      ⟨⟨3,812176⟩,⟨13,812176⟩,270725⟩, ⟨⟨1,333201⟩,⟨1,270726⟩,333201⟩, ⟨⟨1,1443872⟩,⟨13,4331616⟩,1443872⟩, ⟨⟨0,1⟩,⟨1,1443873⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,906⟩,⟨1,793⟩,906⟩,
      ⟨⟨1,6344⟩,⟨7,6344⟩,6344⟩, ⟨⟨1,6767⟩,⟨1,6345⟩,6767⟩, ⟨⟨1,101520⟩,⟨1,6768⟩,101520⟩, ⟨⟨0,1⟩,⟨1,101521⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,906⟩,⟨1,793⟩,906⟩,
      ⟨⟨1,6344⟩,⟨7,6344⟩,6344⟩, ⟨⟨1,6767⟩,⟨1,6345⟩,6767⟩, ⟨⟨1,101520⟩,⟨1,6768⟩,101520⟩, ⟨⟨0,1⟩,⟨1,101521⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,845⟩,⟨1,793⟩,845⟩,
      ⟨⟨1,12688⟩,⟨15,12688⟩,12688⟩, ⟨⟨0,1⟩,⟨1,12689⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,845⟩,⟨1,793⟩,845⟩,
      ⟨⟨1,12688⟩,⟨15,12688⟩,12688⟩, ⟨⟨0,1⟩,⟨1,12689⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,845⟩,⟨1,793⟩,845⟩,
      ⟨⟨1,12688⟩,⟨15,12688⟩,12688⟩, ⟨⟨0,1⟩,⟨1,12689⟩,0⟩]]
  varyingRank := [
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,196⟩,⟨3,196⟩,196⟩, ⟨⟨0,1⟩,⟨1,197⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,196⟩,⟨3,196⟩,196⟩, ⟨⟨0,1⟩,⟨1,197⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,196⟩,⟨3,196⟩,196⟩, ⟨⟨0,1⟩,⟨1,197⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,196⟩,⟨3,196⟩,196⟩, ⟨⟨0,1⟩,⟨1,197⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,196⟩,⟨3,196⟩,196⟩, ⟨⟨1,225⟩,⟨1,197⟩,225⟩,
      ⟨⟨1,1576⟩,⟨7,1576⟩,1576⟩, ⟨⟨0,1⟩,⟨1,1577⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,279⟩,⟨1,262⟩,279⟩,
      ⟨⟨1,4192⟩,⟨15,4192⟩,4192⟩, ⟨⟨0,1⟩,⟨1,4193⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,279⟩,⟨1,262⟩,279⟩,
      ⟨⟨1,4192⟩,⟨15,4192⟩,4192⟩, ⟨⟨0,1⟩,⟨1,4193⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,299⟩,⟨1,262⟩,299⟩,
      ⟨⟨1,2096⟩,⟨7,2096⟩,2096⟩, ⟨⟨0,1⟩,⟨1,2097⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,299⟩,⟨1,262⟩,299⟩,
      ⟨⟨1,2096⟩,⟨7,2096⟩,2096⟩, ⟨⟨1,2113⟩,⟨1,2097⟩,2113⟩, ⟨⟨16915,37511136⟩,⟨17749,37511136⟩,2217⟩, ⟨⟨1,2236⟩,⟨1,2218⟩,2236⟩,
      ⟨⟨1,33552⟩,⟨5,11184⟩,33552⟩, ⟨⟨0,1⟩,⟨1,33553⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,299⟩,⟨1,262⟩,299⟩,
      ⟨⟨1,2096⟩,⟨7,2096⟩,2096⟩, ⟨⟨0,1⟩,⟨1,2097⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,299⟩,⟨1,262⟩,299⟩,
      ⟨⟨1,2096⟩,⟨7,2096⟩,2096⟩, ⟨⟨0,1⟩,⟨1,2097⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,52⟩,⟨1,49⟩,52⟩, ⟨⟨1,784⟩,⟨15,784⟩,784⟩, ⟨⟨0,1⟩,⟨1,785⟩,0⟩]]
  mesh := (.x ⟨1,64⟩ middleBox5 middleBox10)

set_option maxHeartbeats 800000 in
theorem middle_valid : middlePlan.valid = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem middle_size : middlePlan.size = 931 := by decide +kernel

theorem middle_covers {P : ℕ → ℕ → Prop} (h : Claims P middlePlan) :
    ∀ k r : ℕ, 4 ≤ k → 3 ≤ r → P k r := Plan.covers middle_valid h

end Erdos1020.Domains
end FileCertMiddle

/- Erdos1020General/CertFar.lean -/
section FileCertFar
/-! Literal domains of the far certificates.
Generated by notes/chord/exact/domains.py from the saved headers. -/

namespace Erdos1020.Domains

def farBox0 : Mesh := (.x ⟨1,3072⟩ (.y ⟨1,96⟩ (.y ⟨1,192⟩ .leaf .leaf) (.y ⟨1,64⟩ .leaf .leaf)) (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf)))
def farBox1 : Mesh := (.x ⟨1,1536⟩ farBox0 (.x ⟨1,768⟩ (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf)) (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf))))
def farBox2 : Mesh := (.x ⟨1,3072⟩ (.y ⟨1,32⟩ (.y ⟨5,192⟩ .leaf .leaf) (.y ⟨7,192⟩ .leaf .leaf)) (.y ⟨5,192⟩ .leaf (.y ⟨1,32⟩ .leaf .leaf)))
def farBox3 : Mesh := (.x ⟨1,1536⟩ farBox2 (.x ⟨1,768⟩ (.y ⟨5,192⟩ .leaf (.y ⟨1,32⟩ .leaf .leaf)) (.y ⟨5,192⟩ .leaf (.y ⟨1,32⟩ .leaf .leaf))))
def farBox4 : Mesh := (.x ⟨1,192⟩ (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf)) (.x ⟨1,96⟩ (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf)) (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf))))
def farBox5 : Mesh := (.y ⟨11,384⟩ (.y ⟨5,192⟩ .leaf (.x ⟨3,512⟩ .leaf (.x ⟨5,768⟩ .leaf .leaf))) (.x ⟨5,768⟩ .leaf (.y ⟨23,768⟩ .leaf .leaf)))
def farBox6 : Mesh := (.y ⟨1,32⟩ (.x ⟨1,128⟩ (.x ⟨1,192⟩ (.y ⟨5,192⟩ .leaf .leaf) farBox5) (.x ⟨1,96⟩ (.y ⟨5,192⟩ .leaf .leaf) .leaf)) (.x ⟨1,96⟩ (.x ⟨1,192⟩ .leaf .leaf) (.x ⟨3,256⟩ .leaf .leaf)))
def farBox7 : Mesh := (.x ⟨7,384⟩ (.x ⟨1,64⟩ (.y ⟨1,96⟩ .leaf .leaf) (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf))) (.x ⟨1,48⟩ (.y ⟨1,96⟩ .leaf .leaf) (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf))))
def farBox8 : Mesh := (.x ⟨5,192⟩ (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf)) (.y ⟨1,192⟩ (.x ⟨11,384⟩ .leaf .leaf) (.y ⟨1,96⟩ .leaf .leaf)))
def farBox9 : Mesh := (.x ⟨1,32⟩ farBox8 (.x ⟨7,192⟩ (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf)) (.y ⟨1,192⟩ .leaf (.y ⟨1,96⟩ .leaf .leaf))))
def farBox10 : Mesh := (.y ⟨5,128⟩ (.y ⟨7,192⟩ (.y ⟨1,32⟩ .leaf .leaf) (.x ⟨13,768⟩ .leaf .leaf)) (.x ⟨13,768⟩ .leaf (.y ⟨31,768⟩ .leaf .leaf)))
def farBox11 : Mesh := (.x ⟨1,64⟩ (.y ⟨1,32⟩ .leaf (.y ⟨7,192⟩ .leaf .leaf)) (.x ⟨7,384⟩ farBox10 (.y ⟨1,32⟩ .leaf (.x ⟨5,256⟩ .leaf .leaf))))
def farBox12 : Mesh := (.y ⟨1,32⟩ (.x ⟨5,192⟩ (.x ⟨3,128⟩ .leaf .leaf) (.x ⟨1,32⟩ .leaf (.x ⟨7,192⟩ .leaf .leaf))) (.x ⟨11,384⟩ (.x ⟨3,128⟩ .leaf (.x ⟨5,192⟩ .leaf .leaf)) (.x ⟨1,32⟩ .leaf (.x ⟨7,192⟩ .leaf .leaf))))
def farBox13 : Mesh := (.x ⟨5,384⟩ (.x ⟨1,384⟩ (.y ⟨1,48⟩ farBox1 farBox3) (.y ⟨1,48⟩ farBox4 farBox6)) (.y ⟨1,48⟩ (.x ⟨3,128⟩ farBox7 farBox9) (.x ⟨1,48⟩ farBox11 farBox12)))

def farPlan : Plan where
  four := [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨419,11904⟩,⟨461,11904⟩,28⟩, ⟨⟨1,29⟩,⟨1,29⟩,29⟩,
      ⟨⟨237,7192⟩,⟨243,7192⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩, ⟨⟨47,1536⟩,⟨49,1536⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩,
      ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨137,5016⟩,⟨49,1672⟩,36⟩, ⟨⟨1,37⟩,⟨1,37⟩,37⟩, ⟨⟨1,38⟩,⟨1,38⟩,38⟩,
      ⟨⟨211,8448⟩,⟨221,8448⟩,40⟩, ⟨⟨1,41⟩,⟨1,41⟩,41⟩, ⟨⟨331,14104⟩,⟨341,14104⟩,42⟩, ⟨⟨1,43⟩,⟨1,43⟩,43⟩,
      ⟨⟨235,10496⟩,⟨719,31488⟩,44⟩, ⟨⟨1,45⟩,⟨1,45⟩,45⟩, ⟨⟨121,5760⟩,⟨127,5760⟩,47⟩, ⟨⟨1,48⟩,⟨1,48⟩,48⟩,
      ⟨⟨1,49⟩,⟨1,49⟩,49⟩, ⟨⟨395,20384⟩,⟨59,2912⟩,51⟩, ⟨⟨1,52⟩,⟨1,52⟩,52⟩, ⟨⟨107,5978⟩,⟨113,5978⟩,55⟩,
      ⟨⟨1,56⟩,⟨1,56⟩,56⟩, ⟨⟨1,57⟩,⟨1,57⟩,57⟩, ⟨⟨1857,109312⟩,⟨1887,109312⟩,58⟩, ⟨⟨1,59⟩,⟨1,59⟩,59⟩,
      ⟨⟨477,28792⟩,⟨483,28792⟩,60⟩, ⟨⟨1,61⟩,⟨1,61⟩,61⟩, ⟨⟨45,3136⟩,⟨51,3136⟩,69⟩, ⟨⟨1,70⟩,⟨1,70⟩,70⟩,
      ⟨⟨1,71⟩,⟨1,71⟩,71⟩, ⟨⟨11,840⟩,⟨51,3640⟩,76⟩, ⟨⟨1,77⟩,⟨1,77⟩,77⟩, ⟨⟨1,78⟩,⟨1,78⟩,78⟩,
      ⟨⟨23,1960⟩,⟨5,392⟩,85⟩, ⟨⟨1,89⟩,⟨1,86⟩,89⟩, ⟨⟨359,33712⟩,⟨377,33712⟩,93⟩, ⟨⟨1,94⟩,⟨1,94⟩,94⟩,
      ⟨⟨95,9212⟩,⟨97,9212⟩,96⟩, ⟨⟨1,97⟩,⟨1,97⟩,97⟩, ⟨⟨1,98⟩,⟨1,98⟩,98⟩, ⟨⟨1,99⟩,⟨1,99⟩,99⟩,
      ⟨⟨1,100⟩,⟨1,100⟩,100⟩, ⟨⟨67,6930⟩,⟨23,2310⟩,103⟩, ⟨⟨1,104⟩,⟨1,104⟩,104⟩, ⟨⟨1,105⟩,⟨1,105⟩,105⟩,
      ⟨⟨283,31152⟩,⟨887,93456⟩,110⟩, ⟨⟨1,111⟩,⟨1,111⟩,111⟩, ⟨⟨1,112⟩,⟨1,112⟩,112⟩, ⟨⟨451,52392⟩,⟨155,17464⟩,116⟩,
      ⟨⟨1,117⟩,⟨1,117⟩,117⟩, ⟨⟨1,118⟩,⟨1,118⟩,118⟩, ⟨⟨17,2310⟩,⟨293,34650⟩,135⟩, ⟨⟨1,136⟩,⟨1,136⟩,136⟩,
      ⟨⟨547,80512⟩,⟨589,80512⟩,147⟩, ⟨⟨1,148⟩,⟨1,148⟩,148⟩, ⟨⟨241,38080⟩,⟨1283,190400⟩,158⟩, ⟨⟨1,162⟩,⟨1,159⟩,162⟩,
      ⟨⟨163,27825⟩,⟨57,9275⟩,170⟩, ⟨⟨1,175⟩,⟨1,171⟩,175⟩, ⟨⟨7,1584⟩,⟨1,176⟩,226⟩, ⟨⟨1,227⟩,⟨1,227⟩,227⟩,
      ⟨⟨1,228⟩,⟨1,228⟩,228⟩, ⟨⟨731,181600⟩,⟨3977,908000⟩,248⟩, ⟨⟨1,249⟩,⟨1,249⟩,249⟩, ⟨⟨1,250⟩,⟨1,250⟩,250⟩,
      ⟨⟨87,27467⟩,⟨329,82401⟩,315⟩, ⟨⟨1,363⟩,⟨1,316⟩,363⟩, ⟨⟨3,1816⟩,⟨5,1816⟩,605⟩, ⟨⟨1,881⟩,⟨1,606⟩,881⟩,
      ⟨⟨5,9696⟩,⟨11,9696⟩,1939⟩, ⟨⟨0,1⟩,⟨1,1940⟩,0⟩]
  varyingRows := [
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,58⟩,⟨1,49⟩,58⟩, ⟨⟨3,224⟩,⟨27,1568⟩,74⟩,
      ⟨⟨1,98⟩,⟨1,75⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,54⟩,⟨1,49⟩,54⟩, ⟨⟨19,1568⟩,⟨29,1568⟩,82⟩,
      ⟨⟨1,98⟩,⟨1,83⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,131⟩,⟨1,99⟩,131⟩, ⟨⟨1,396⟩,⟨1,132⟩,396⟩, ⟨⟨0,1⟩,⟨1,397⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,105⟩,⟨1,99⟩,105⟩, ⟨⟨1,1584⟩,⟨5,528⟩,1584⟩, ⟨⟨0,1⟩,⟨1,1585⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,105⟩,⟨1,99⟩,105⟩, ⟨⟨1,1584⟩,⟨5,528⟩,1584⟩, ⟨⟨0,1⟩,⟨1,1585⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨5,392⟩,⟨1,56⟩,78⟩,
      ⟨⟨1,98⟩,⟨1,79⟩,98⟩, ⟨⟨1,105⟩,⟨1,99⟩,105⟩, ⟨⟨1,1584⟩,⟨5,528⟩,1584⟩, ⟨⟨0,1⟩,⟨1,1585⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,58⟩,⟨1,49⟩,58⟩, ⟨⟨3,224⟩,⟨27,1568⟩,74⟩,
      ⟨⟨1,98⟩,⟨1,75⟩,98⟩, ⟨⟨1,105⟩,⟨1,99⟩,105⟩, ⟨⟨1,1584⟩,⟨5,528⟩,1584⟩, ⟨⟨0,1⟩,⟨1,1585⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,58⟩,⟨1,49⟩,58⟩, ⟨⟨3,224⟩,⟨27,1568⟩,74⟩,
      ⟨⟨1,98⟩,⟨1,75⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,58⟩,⟨1,49⟩,58⟩, ⟨⟨3,224⟩,⟨27,1568⟩,74⟩,
      ⟨⟨1,98⟩,⟨1,75⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,58⟩,⟨1,49⟩,58⟩, ⟨⟨3,224⟩,⟨27,1568⟩,74⟩,
      ⟨⟨1,98⟩,⟨1,75⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,48⟩,⟨1,33⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩,
      ⟨⟨1,98⟩,⟨1,72⟩,98⟩, ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨181,8448⟩,⟨251,8448⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩,
      ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩, ⟨⟨1,98⟩,⟨1,72⟩,98⟩,
      ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨181,8448⟩,⟨251,8448⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩,
      ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩, ⟨⟨1,98⟩,⟨1,72⟩,98⟩,
      ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨181,8448⟩,⟨251,8448⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩,
      ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩, ⟨⟨1,98⟩,⟨1,72⟩,98⟩,
      ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨0,1⟩,⟨1,793⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨181,8448⟩,⟨251,8448⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩,
      ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩, ⟨⟨1,98⟩,⟨1,72⟩,98⟩,
      ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,845⟩,⟨1,793⟩,845⟩, ⟨⟨1,12688⟩,⟨15,12688⟩,12688⟩,
      ⟨⟨0,1⟩,⟨1,12689⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨181,8448⟩,⟨251,8448⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩,
      ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩, ⟨⟨1,98⟩,⟨1,72⟩,98⟩,
      ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,845⟩,⟨1,793⟩,845⟩, ⟨⟨1,12688⟩,⟨15,12688⟩,12688⟩,
      ⟨⟨0,1⟩,⟨1,12689⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨31,1408⟩,⟨41,1408⟩,45⟩,
      ⟨⟨1,48⟩,⟨1,46⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩, ⟨⟨1,98⟩,⟨1,72⟩,98⟩,
      ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,845⟩,⟨1,793⟩,845⟩, ⟨⟨1,12688⟩,⟨15,12688⟩,12688⟩,
      ⟨⟨0,1⟩,⟨1,12689⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨31,1408⟩,⟨41,1408⟩,45⟩,
      ⟨⟨1,48⟩,⟨1,46⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩, ⟨⟨1,98⟩,⟨1,72⟩,98⟩,
      ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,845⟩,⟨1,793⟩,845⟩, ⟨⟨1,12688⟩,⟨15,12688⟩,12688⟩,
      ⟨⟨0,1⟩,⟨1,12689⟩,0⟩],
    [⟨⟨1,32⟩,⟨1,24⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨31,1408⟩,⟨41,1408⟩,45⟩,
      ⟨⟨1,48⟩,⟨1,46⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨11,784⟩,⟨13,784⟩,71⟩, ⟨⟨1,98⟩,⟨1,72⟩,98⟩,
      ⟨⟨1,113⟩,⟨1,99⟩,113⟩, ⟨⟨1,792⟩,⟨7,792⟩,792⟩, ⟨⟨1,845⟩,⟨1,793⟩,845⟩, ⟨⟨1,12688⟩,⟨15,12688⟩,12688⟩,
      ⟨⟨0,1⟩,⟨1,12689⟩,0⟩]]
  varyingRank := [
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨0,1⟩,⟨1,49⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,196⟩,⟨3,196⟩,196⟩, ⟨⟨1,210⟩,⟨1,197⟩,210⟩,
      ⟨⟨1,3152⟩,⟨15,3152⟩,3152⟩, ⟨⟨0,1⟩,⟨1,3153⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,196⟩,⟨3,196⟩,196⟩, ⟨⟨1,286⟩,⟨1,197⟩,286⟩,
      ⟨⟨5,3152⟩,⟨11,3152⟩,630⟩, ⟨⟨0,1⟩,⟨1,631⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,196⟩,⟨3,196⟩,196⟩, ⟨⟨1,394⟩,⟨1,197⟩,394⟩,
      ⟨⟨0,1⟩,⟨1,395⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,65⟩,⟨1,49⟩,65⟩, ⟨⟨1,196⟩,⟨3,196⟩,196⟩, ⟨⟨1,242⟩,⟨1,197⟩,242⟩,
      ⟨⟨3,3152⟩,⟨13,3152⟩,1050⟩, ⟨⟨0,1⟩,⟨1,1051⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,279⟩,⟨1,262⟩,279⟩,
      ⟨⟨1,4192⟩,⟨15,4192⟩,4192⟩, ⟨⟨0,1⟩,⟨1,4193⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,322⟩,⟨1,262⟩,322⟩,
      ⟨⟨3,4192⟩,⟨13,4192⟩,1397⟩, ⟨⟨0,1⟩,⟨1,1398⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,349⟩,⟨1,262⟩,349⟩,
      ⟨⟨1,1048⟩,⟨3,1048⟩,1048⟩, ⟨⟨0,1⟩,⟨1,1049⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨1,419⟩,⟨1,262⟩,419⟩,
      ⟨⟨3,2096⟩,⟨5,2096⟩,698⟩, ⟨⟨0,1⟩,⟨1,699⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,60⟩,⟨1,49⟩,60⟩, ⟨⟨3,784⟩,⟨13,784⟩,261⟩, ⟨⟨0,1⟩,⟨1,262⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩],
    [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,55⟩,⟨1,49⟩,55⟩, ⟨⟨1,392⟩,⟨1,56⟩,392⟩, ⟨⟨0,1⟩,⟨1,393⟩,0⟩]]
  mesh := farBox13

set_option maxHeartbeats 800000 in
theorem far_valid : farPlan.valid = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem far_size : farPlan.size = 908 := by decide +kernel

theorem far_covers {P : ℕ → ℕ → Prop} (h : Claims P farPlan) :
    ∀ k r : ℕ, 4 ≤ k → 3 ≤ r → P k r := Plan.covers far_valid h

end Erdos1020.Domains
end FileCertFar
