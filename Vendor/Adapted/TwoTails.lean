module

/- Adapted from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md. -/
public import Vendor.Adapted.Rank

@[expose] public section

/-! Independent truncations of the reciprocal rank and reciprocal number of centres. -/
open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters.AllRanks
open Weights
variable {m r i : ℕ} {x : ℝ}

theorem portion (f : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a) (ht : a < 1) (w : ℕ)
    (bound : ∀ i, |f i| ≤ a^(i+w)) (n k : ℕ) (le : n ≤ k) :
    |∑ i ∈ range k, f i - ∑ i ∈ range n, f i| ≤ a^(n+w)/(1-a) := by
  have pos := sub_pos.mpr ht
  have g (k : ℕ) (le : n ≤ k) :
      |∑ i ∈ range k, f i - ∑ i ∈ range n, f i| ≤
        a^(n+w)/(1-a) - a^(k+w)/(1-a) := by
    induction k, le using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have u : a^(k+w)/(1-a)-a^(k+1+w)/(1-a) = a^(k+w) := by
        rw [show k+1+w=k+w+1 by omega,pow_succ]
        field_simp
      rw [sum_range_succ,add_sub_right_comm]
      exact (abs_add_le _ _).trans (by linarith only [u,ih,bound k])
  exact (g k le).trans (sub_le_self _ (by positivity))

def expansion (m r n d : ℕ) :=
  -(∑ j ∈ range (n+1), (reciprocal r)^j/((j:ℝ)+1)) +
    reciprocal m*horner (reciprocal m) (coeff (reciprocal r)) 0 d

def cost (a : ℝ) (n : ℕ) : ℝ := a^(n+1)/(1-a)

theorem combined (hm : 9 ≤ m) (hr : 2 ≤ r) (n d : ℕ) :
    |logValue m r - expansion m r n d| ≤ cost (reciprocal r) n + cost (reciprocal m) d := by
  have hy := rec_pos (by omega : 1 ≤ r)
  have hx := rec_pos (by omega : 1 ≤ m)
  let f (i : ℕ) := (reciprocal r)^i/((i:ℝ)+1)
  let g (i : ℕ) := (reciprocal m)^(i+1)*wave r i
  have ef (i : ℕ) : |f i| ≤ (reciprocal r)^(i+0) := by
    unfold f
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by simp)
  have eg (i : ℕ) : |g i| ≤ (reciprocal m)^(i+1) := by
    unfold g
    rw [abs_mul,abs_pow,abs_of_pos hx]
    exact mul_le_of_le_one_right (by positivity) (coefficient hr i)
  have ex : expansion m r n d = -(∑ i ∈ range (n+1), f i)+∑ i ∈ range d, g i := by
    simp only [expansion,f,g,horner_sum,Nat.zero_add,coeff,faul_mean (by omega : 1 ≤ r),
      wave,mul_sum,pow_succ',mul_assoc]
  refine le_of_tendsto (((logarithm_limit (by omega : 8 ≤ m) hr).sub_const
    (expansion m r n d)).abs) (eventually_atTop.2 ⟨max n d,fun k hk => ?_⟩)
  have b := portion f hy.le (rec_lt hr) 0 ef (n+1) (k+1) (by omega)
  have c := portion g hx.le (rec_lt (by omega : 2 ≤ m)) 1 eg d k (by omega)
  have equal : logPart (reciprocal m) r k - expansion m r n d =
      -((∑ i ∈ range (k+1), f i)-∑ i ∈ range (n+1), f i) +
      ((∑ i ∈ range k, g i)-∑ i ∈ range d, g i) := by
    rw [ex,logPart]
    unfold f g
    ring
  rw [equal]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add b c

theorem restore (hm : 9 ≤ m) (hr : 2 ≤ r) :
    Real.exp (logValue m r) = failure (m+1) r :=
  Real.exp_log (failure_pos (by omega) (by omega))

theorem recover (hm : 9 ≤ m) (hr : 2 ≤ r) :
    failure (m+1) r * Real.exp (change m r) = failure m r := by
  have p := rec_pos (by omega : 1 ≤ m)
  have f := restore hm hr
  rw [← f,← Real.exp_add,change,deltaLog,mul_div_cancel₀ _ (by positivity),add_sub_cancel,
      Real.exp_log (failure_pos (by omega) (by omega))]

theorem bounded (hm : 9 ≤ m) (hr : 2 ≤ r) : |logValue m r| ≤ 2 := by
  have h := restore hm hr
  have f := failure_pos (show 2 ≤ m+1 by omega) hr
  have a : 1 ≤ (r:ℝ)-1 := by
    have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
    linarith
  have b := inv_D_upper (show 1 ≤ m by omega) hr
  have c := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) a
  have u : 1/failure (m+1) r ≤ 4 := by linarith
  rw [div_le_iff₀ f] at u
  have d : 4 ≤ Real.exp 2 := by
    have p : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith
  have e := Erdos1020.Slice.Traces.failure_le_weight (show 2 ≤ m+1 by omega) hr
  have v := up_nonneg (show 2 ≤ m+1 by omega) hr
  unfold upWeight at v
  rw [abs_le,← Real.exp_le_exp,← Real.exp_le_exp (x := logValue m r),h,Real.exp_neg]
  constructor
  · rw [← one_div,div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left d f.le]
  linarith

end Erdos1020.Slice.Parameters.AllRanks
end
