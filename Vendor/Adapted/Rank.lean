module

public import Vendor.Erdos1020General.PencilFront

@[expose] public section

/-!
Uniform bounds for all ranks, including the preceding rank.

The logarithmic series and its difference come from ParamLimit and
ParamMajorant by Rasmus Hjulskov (MIT, see Vendor/README.md).  In each power average
we retain the factor (1-1/r)^j.  It cancels the loss in the geometric sum.
Consequently the horizontal truncation is independent of the rank.
-/
open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters.AllRanks
open Weights
variable {m r i : ℕ} {x : ℝ}

theorem half (hr : 2 ≤ r) : reciprocal r ≤ 1/2 := by
  simpa only [Nat.cast_ofNat] using rec_cap hr (by decide)

theorem index (hr : 2 ≤ r) (hx : 0 ≤ x) (tx : x ≤ 1/8) (hi : i < r) :
    |atIndex x r i| ≤ 1/2 ∧ |divided x r i| ≤ 1/2 := by
  obtain ⟨hl,hu⟩ := location_bounds hi
  have a : |atIndex x r i| ≤ 1/8 := by
    rw [atIndex,abs_neg,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right hx hu).trans tx
  have p := sub_pos.mpr (rec_lt hr)
  have b : 1/(1-reciprocal r) ≤ 2 := by
    rw [div_le_iff₀ p]
    linarith only [half hr]
  refine ⟨by linarith,?_⟩
  rw [divided,abs_mul,abs_of_pos (by positivity : 0 < 1/(1-reciprocal r))]
  exact (mul_le_mul a b (by positivity) (by norm_num)).trans (by norm_num)

theorem logarithm (hr : 2 ≤ r) (hx : 0 ≤ x) (tx : x ≤ 1/8) :
    Tendsto (logPart x r) atTop (𝓝 (Real.log (varyingRows x r))) := by
  have a : |reciprocal r| ≤ 1/2 := by
    rw [abs_of_pos (rec_pos (by omega))]
    exact half hr
  have p := (series_limit a).comp (tendsto_add_atTop_nat 1)
  rw [log_prod hr hx,show logPart x r = _ from funext (log_terms hr x)]
  refine (p.const_mul (-(r:ℝ))).add (tendsto_finsetSum (range r) fun i hi => ?_)
  have g := index hr hx tx (mem_range.mp hi)
  exact (series_limit g.1).sub (series_limit g.2)

theorem logarithm_limit (hm : 8 ≤ m) (hr : 2 ≤ r) :
    Tendsto (logPart (reciprocal m) r) atTop (𝓝 (logValue m r)) := by
  rw [logValue,← fixed_rank (by omega) (by omega)]
  exact logarithm hr (rec_pos (by omega)).le (by simpa only [Nat.cast_ofNat] using rec_cap hm (by decide))

theorem difference_limit (hm : 9 ≤ m) (hr : 2 ≤ r) :
    Tendsto (diffPart (reciprocal m) r) atTop (𝓝 (deltaLog m r)) := by
  have a := logarithm_limit (by omega : 8 ≤ m-1) hr
  rw [logValue,Nat.sub_add_cancel (by omega : 1 ≤ m),rec_prev (by omega : 2 ≤ m)] at a
  have b := (a.sub (logarithm_limit (by omega : 8 ≤ m) hr)).div_const ((reciprocal m)^2)
  have p := rec_pos (by omega : 1 ≤ m)
  simp only [diff_terms (rec_lt (by omega : 2 ≤ m)),mul_div_cancel_left₀ _
    (show (reciprocal m)^2 ≠ 0 by positivity)] at b
  exact b

theorem mean (hr : 2 ≤ r) (j : ℕ) :
    powerMean r j ≤ (1-reciprocal r)^j := by
  have hy := rec_pos (by omega : 1 ≤ r)
  have e : reciprocal r * (r:ℝ) = 1 := by
    rw [reciprocal,one_div,inv_mul_cancel₀ (by positivity)]
  have a (i : ℕ) (hi : i ∈ range r) : location r i ≤ 1-reciprocal r := by
    have b : (i:ℝ)+1 ≤ r := by exact_mod_cast mem_range.mp hi
    unfold location
    linarith only [mul_le_mul_of_nonneg_right b hy.le,e]
  unfold powerMean
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := range r) (fun i hi =>
    pow_le_pow_left₀ (location_bounds (mem_range.mp hi)).1 (a i hi) j)) hy.le).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,e,one_mul]

theorem coefficient (hr : 2 ≤ r) (j : ℕ) : |wave r j| ≤ 1 := by
  have hy := rec_pos (by omega : 1 ≤ r)
  have hy' := rec_lt hr
  have a := (mean_bounds (by omega : 1 ≤ r) (j+1)).1
  have b := mean hr (j+1)
  obtain ⟨c,d⟩ := geo_bounds hy.le hy' (j+1)
  have pos := sub_pos.mpr hy'
  rw [wave,abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg a,abs_of_nonneg c,abs_of_pos (by positivity : 0 < (j:ℝ)+1),
    div_le_iff₀ (by positivity)]
  refine (mul_le_mul b d c (by positivity)).trans (le_of_eq ?_)
  rw [mul_left_comm,← mul_pow,one_div,mul_inv_cancel₀ pos.ne',one_pow,mul_one,
    Nat.cast_succ,one_mul]


def slopeCap (a : ℝ) := 1/(a-1)
def tail (a : ℝ) (j : ℕ) :=
  let r := slopeCap a
  a*r^(j+1)*(((j:ℝ)+1)/(1-r)+r/(1-r)^2)

variable {a : ℝ}
theorem rate (p : 9 ≤ a) : 0 ≤ slopeCap a ∧ slopeCap a < 1 := by
  have h : 0 < a-1 := by linarith only [p]
  unfold slopeCap
  exact ⟨by positivity,(div_lt_one h).mpr (by linarith only [p])⟩

theorem step (hr : 2 ≤ r) (hx : 0 ≤ x) (p : 9 ≤ a) (tx : x ≤ 1/a) (n : ℕ) :
    |diffPart x r (n+1)-diffPart x r n| ≤ a*((n:ℝ)+1)*(slopeCap a)^(n+1) := by
  have pa : 0 < a := by linarith
  have pm : 0 < a-1 := by linarith
  have small : x < 1 := tx.trans_lt ((div_lt_one pa).mpr (by linarith))
  obtain ⟨u,b⟩ := geo_bounds hx small (n+1)
  have d := sub_pos.mpr small
  have c : 1/(1-x) ≤ a/(a-1) := by
    rw [div_le_div_iff₀ d pm]
    linarith only [(le_div_iff₀ pa).mp tx]
  have t := b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c _) (by positivity))
  rw [Nat.cast_succ] at t
  rw [diffPart,diffPart,sum_range_succ,add_sub_cancel_left,abs_mul,abs_mul,abs_pow,
    abs_of_nonneg hx,abs_of_nonneg u]
  have h := (mul_le_of_le_one_right (pow_nonneg hx n) (coefficient hr n)).trans
    (pow_le_pow_left₀ hx tx n)
  refine (mul_le_mul h t u (by positivity)).trans (le_of_eq ?_)
  rw [show slopeCap a = 1/a*(a/(a-1)) by unfold slopeCap;field_simp,
    mul_pow,pow_succ (1/a)]
  field_simp

theorem tail_pos (p : 9 ≤ a) (j : ℕ) : 0 ≤ tail a j := by
  obtain ⟨l,u⟩ := rate p
  have h := sub_pos.mpr u
  have pa : 0 < a := by linarith
  unfold tail
  positivity

theorem tail_step (p : 9 ≤ a) (i : ℕ) :
    a*((i:ℝ)+1)*(slopeCap a)^(i+1) = tail a i-tail a (i+1) := by
  have v := sub_pos.mpr (rate p).2
  simp only [tail,pow_succ _ (i+1),Nat.cast_succ]
  field_simp
  ring

theorem difference (hm : 9 ≤ m) (hr : 2 ≤ r) (p : 9 ≤ a) (upper : reciprocal m ≤ 1/a)
    (n : ℕ) : |deltaLog m r-diffPart (reciprocal m) r n| ≤ tail a n := by
  refine telescope_bound _ _ _ (difference_limit hm hr) (tail_pos p) (fun i => ?_) n
  exact (step hr (rec_pos (by omega)).le p upper i).trans (tail_step p i).le

theorem small (hm : 9 ≤ m) (hr : 2 ≤ r) : |change m r| < 1/40 := by
  have u : reciprocal m ≤ 1/9 := by
    simpa only [Nat.cast_ofNat] using rec_cap hm (by decide)
  have a := difference hm hr (by norm_num) u 0
  rw [show diffPart (reciprocal m) r 0 = 0 by simp [diffPart],sub_zero] at a
  have b := lt_of_le_of_lt a (show tail 9 0 < 2 by norm_num [tail,slopeCap])
  have x := rec_pos (by omega : 1 ≤ m)
  rw [change,abs_mul,abs_pow,abs_of_pos x]
  exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ x.le u 2)
    b.le (abs_nonneg _) (by positivity)) (by norm_num)

end Erdos1020.Slice.Parameters.AllRanks
end
