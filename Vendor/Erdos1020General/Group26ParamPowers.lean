module

public import Vendor.Erdos1020General.Group25ReduceSmall

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/ParamPowers.lean -/
section FileParamPowers
/-! The power averages in the two corner expansions, computed by telescoping. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def location (r i : ℕ) := (i:ℝ)*reciprocal r
def powerMean (r j : ℕ) := reciprocal r * ∑ i ∈ range r, location r i ^ j

theorem location_bounds (hi : i < r) : 0 ≤ location r i ∧ location r i ≤ 1 := by
  have hr : 1 ≤ r := by omega
  have p := rec_pos hr
  rw [location]
  refine ⟨by positivity,?_⟩
  rw [reciprocal,← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hi.le

theorem mean_zero (hr : 1 ≤ r) : powerMean r 0 = 1 := by
  rw [powerMean]
  simp only [pow_zero,sum_const,card_range,nsmul_eq_mul,mul_one,reciprocal]
  field_simp

theorem mean_bounds (hr : 1 ≤ r) (j : ℕ) : 0 ≤ powerMean r j ∧ powerMean r j ≤ 1 := by
  have hy := rec_pos hr
  constructor
  · exact mul_nonneg hy.le
      (sum_nonneg fun i hi => pow_nonneg (location_bounds (mem_range.mp hi)).1 j)
  rw [← mean_zero hr,powerMean,powerMean]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hy.le
  rw [pow_zero]
  exact pow_le_one₀ (location_bounds (mem_range.mp hi)).1 (location_bounds (mem_range.mp hi)).2

theorem adjacent (r i j : ℕ) :
    location r (i+1)^(j+1) - location r i^(j+1) =
      ∑ a ∈ range (j+1), (j+1).choose a * (reciprocal r)^(j-a) *
        (reciprocal r * location r i ^ a) := by
  rw [show location r (i+1) = location r i + reciprocal r by
    rw [location,location,Nat.cast_succ]; ring,add_pow,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,add_sub_cancel_right]
  refine sum_congr rfl fun a ha => ?_
  rw [show j+1-a = j-a+1 by have := mem_range.mp ha; omega,pow_succ]
  ring

theorem power_sum (hr : 1 ≤ r) (j : ℕ) :
    (∑ a ∈ range (j+1), (j+1).choose a * (reciprocal r)^(j-a)*powerMean r a) = 1 := by
  simp only [powerMean,mul_sum]
  rw [sum_comm]
  have e := sum_range_sub (fun i => (location r i)^(j+1)) r
  simp only [adjacent] at e
  rw [e]
  have a : location r r = 1 := by rw [location,reciprocal]; field_simp
  have b : location r 0 = 0 := by simp [location]
  simp [a,b]

theorem power_step (hr : 1 ≤ r) (j : ℕ) :
    powerMean r j =
      (1-∑ a ∈ range j, (j+1).choose a * (reciprocal r)^(j-a)*powerMean r a) /
        ((j:ℝ)+1) := by
  have e := power_sum hr j
  rw [sum_range_succ,Nat.choose_succ_self_right,Nat.cast_succ,Nat.sub_self,pow_zero,
    mul_one] at e
  rw [eq_div_iff (by positivity)]
  linarith only [e]

def geo (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (1+geo x j)/(1-x)

theorem geo_eq (hx : x < 1) (j : ℕ) :
    (1/(1-x))^j = 1+x*geo x j := by
  have v := sub_pos.mpr hx
  induction j with
  | zero => simp [geo]
  | succ j ih =>
    rw [pow_succ,ih,geo]
    field_simp
    ring

theorem geo_bounds (hx : 0 ≤ x) (tx : x < 1) (j : ℕ) :
    0 ≤ geo x j ∧ geo x j ≤ (j:ℝ)*(1/(1-x))^j := by
  have v := sub_pos.mpr tx
  induction j with
  | zero => simp [geo]
  | succ j ih =>
    have e : 1 ≤ (1/(1-x))^j := by
      rw [geo_eq tx]
      exact le_add_of_nonneg_right (mul_nonneg hx ih.1)
    rw [geo,pow_succ,Nat.cast_succ,← mul_assoc,← div_eq_mul_one_div]
    refine ⟨div_nonneg (add_nonneg zero_le_one ih.1) v.le,
      div_le_div_of_nonneg_right ?_ v.le⟩
    linarith only [ih.2,e]

end Erdos1020.Slice.Parameters
end
end FileParamPowers

/- Erdos1020General/ParamExpand.lean -/
section FileParamExpand
/-! Expansion about x=0, with j indexing the term of degree j+1. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def wave (r j : ℕ) :=
  (-1:ℝ)^(j+1+1) * powerMean r (j+1) * geo (reciprocal r) (j+1) / ((j:ℝ)+1)

def logPart (x : ℝ) (r n : ℕ) :=
  -(∑ j ∈ range (n+1), (reciprocal r)^j/((j:ℝ)+1)) +
  ∑ j ∈ range n, x^(j+1)*wave r j

def diffPart (x : ℝ) (r n : ℕ) :=
  ∑ j ∈ range n, x^j * wave r j * geo x (j+1)

def atIndex (x : ℝ) (r i : ℕ) := -(x * location r i)
def divided (x : ℝ) (r i : ℕ) := atIndex x r i * (1/(1-reciprocal r))

theorem log_term (hr : 2 ≤ r) (x : ℝ) (j : ℕ) :
    x^(j+1)*wave r j =
      ∑ i ∈ range r, ((atIndex x r i)^(j+1)/((j:ℝ)+1) -
        (divided x r i)^(j+1)/((j:ℝ)+1)) := by
  let y := reciprocal r
  let c := (-1:ℝ)^(j+1+1) * y * geo y (j+1) / ((j:ℝ)+1)
  have e (i : ℕ) :
      (atIndex x r i)^(j+1)/((j:ℝ)+1) - (divided x r i)^(j+1)/((j:ℝ)+1) =
        (x^(j+1)*c)*location r i^(j+1) := by
    rw [divided,mul_pow,geo_eq (rec_lt hr),atIndex,neg_eq_neg_one_mul,mul_pow,mul_pow]
    unfold c y
    ring
  simp only [e,← mul_sum,wave,powerMean]
  unfold c y
  ring

theorem log_terms (hr : 2 ≤ r) (x : ℝ) (n : ℕ) :
    logPart x r n = -(r:ℝ) * series (n+1) (reciprocal r) +
      ∑ i ∈ range r, (series n (atIndex x r i) - series n (divided x r i)) := by
  rw [logPart,series,mul_sum]
  congr 1
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ,reciprocal]
    field_simp
  simp only [log_term hr,series,← sum_sub_distrib]
  exact sum_comm

theorem diff_term (hx : x < 1) (j : ℕ) :
    (x/(1-x))^(j+1)-x^(j+1) = x^2 * (x^j * geo x (j+1)) := by
  rw [div_eq_mul_one_div,mul_pow,geo_eq hx]
  ring

theorem diff_terms (hx : x < 1) (r n : ℕ) :
    logPart (x/(1-x)) r n - logPart x r n = x^2*diffPart x r n := by
  rw [logPart,logPart,add_sub_add_left_eq_sub,← sum_sub_distrib,diffPart,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sub_mul,diff_term hx]
  ring

theorem log_factor (hr : 2 ≤ r) (hx : 0 ≤ x) (hi : i < r) :
    Real.log (1-1/((r:ℝ)+i*x)) =
      Real.log (1-reciprocal r) +
        (-Real.log (1-atIndex x r i) - -Real.log (1-divided x r i)) := by
  have p := sub_pos.mpr (rec_lt hr)
  have c := (location_bounds hi).1
  have a : 0 < 1-atIndex x r i := by
    rw [atIndex,sub_neg_eq_add]
    positivity
  have b : 0 < 1-divided x r i := by
    rw [divided,atIndex,neg_mul,sub_neg_eq_add]
    positivity
  have u : 1-1/((r:ℝ)+i*x) =
      (1-reciprocal r)*(1-divided x r i)/(1-atIndex x r i) := by
    rw [eq_div_iff a.ne',divided,atIndex,location]
    have pos : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
    unfold reciprocal at *
    field_simp
    ring
  rw [u,Real.log_div (mul_pos p b).ne' a.ne',Real.log_mul p.ne' b.ne']
  ring

end Erdos1020.Slice.Parameters
end
end FileParamExpand

/- Erdos1020General/ParamLimit.lean -/
section FileParamLimit
/-! Convergence to the logarithm and to the scaled difference of adjacent logarithms. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

theorem rec_cap (hk : k ≤ r) (h : 1 ≤ k) : reciprocal r ≤ 1/(k:ℝ) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk)

theorem low_y (hr : 23 ≤ r) : reciprocal r ≤ 1/23 := by
  simpa only [Nat.cast_ofNat] using rec_cap hr (by decide)

theorem reciprocal_cap (hx : x ≤ 1/23) : 1/(1-x) ≤ 23/22 := by
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  linarith

theorem index_bounds (hr : 23 ≤ r) (hx : 0 ≤ x) (tx : x ≤ 1/23) (hi : i < r) :
    |atIndex x r i| ≤ 1/2 ∧ |divided x r i| ≤ 1/2 := by
  obtain ⟨hl,hu⟩ := location_bounds hi
  have a : |atIndex x r i| ≤ 1/23 := by
    rw [atIndex,abs_neg,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right hx hu).trans tx
  have p := sub_pos.mpr (rec_lt (by omega : 2 ≤ r))
  refine ⟨by linarith,?_⟩
  rw [divided,abs_mul,abs_of_pos (by positivity : 0 < 1/(1-reciprocal r))]
  exact (mul_le_mul a (reciprocal_cap (low_y hr)) (by positivity) (by norm_num)).trans
    (by norm_num)

theorem log_prod (hr : 2 ≤ r) (hx : 0 ≤ x) :
    Real.log (varyingRows x r) = -(r:ℝ)* -Real.log (1-reciprocal r) +
      ∑ i ∈ range r, (-Real.log (1-atIndex x r i) - -Real.log (1-divided x r i)) := by
  have a : 1 < (r:ℝ) := by exact_mod_cast (show 1 < r by omega)
  have f (i : ℕ) (_ : i ∈ range r) : 1-1/((r:ℝ)+i*x) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos,div_lt_iff₀ (by positivity),one_mul]
    exact lt_of_lt_of_le a (le_add_of_nonneg_right (by positivity))
  have e := sum_const (s := range r) (Real.log (1-reciprocal r))
  rw [card_range,nsmul_eq_mul] at e
  rw [varyingRows,Real.log_prod f,neg_mul_neg,← e,← sum_add_distrib]
  exact sum_congr rfl fun i hi => log_factor hr hx (mem_range.mp hi)

theorem log_limit (hr : 23 ≤ r) (hx : 0 ≤ x) (tx : x ≤ 1/23) :
    Tendsto (logPart x r) atTop (𝓝 (Real.log (varyingRows x r))) := by
  have a : |reciprocal r| ≤ 1/2 := by
    rw [abs_of_pos (rec_pos (by omega))]
    linarith [low_y hr]
  have p := (series_limit a).comp (tendsto_add_atTop_nat 1)
  have t := (show 2 ≤ r by omega)
  rw [log_prod t hx,show logPart x r = _ from funext (log_terms t x)]
  refine (p.const_mul (-(r:ℝ))).add (tendsto_finsetSum (range r) fun i hi => ?_)
  have g := index_bounds hr hx tx (mem_range.mp hi)
  exact (series_limit g.1).sub (series_limit g.2)

def logValue (m r : ℕ) := Real.log (failure (m+1) r)
def deltaLog (m r : ℕ) :=
  (Real.log (failure m r)-logValue m r)/(reciprocal m)^2

theorem limit_L (hm : 23 ≤ m) (hr : 23 ≤ r) :
    Tendsto (logPart (reciprocal m) r) atTop (𝓝 (logValue m r)) := by
  rw [logValue,← fixed_rank (by omega) (by omega)]
  exact log_limit hr (rec_pos (by omega)).le (low_y hm)

theorem limit_H (hm : 24 ≤ m) (hr : 23 ≤ r) :
    Tendsto (diffPart (reciprocal m) r) atTop (𝓝 (deltaLog m r)) := by
  have a := limit_L (by omega : 23 ≤ m-1) hr
  rw [logValue,Nat.sub_add_cancel (by omega : 1 ≤ m),rec_prev (by omega : 2 ≤ m)] at a
  have b := (a.sub (limit_L (by omega : 23 ≤ m) hr)).div_const ((reciprocal m)^2)
  have p := rec_pos (by omega : 1 ≤ m)
  simp only [diff_terms (rec_lt (by omega : 2 ≤ m)),mul_div_cancel_left₀ _
    (show (reciprocal m)^2 ≠ 0 by positivity)] at b
  exact b

end Erdos1020.Slice.Parameters
end
end FileParamLimit

/- Erdos1020General/ParamMajorant.lean -/
section FileParamMajorant
/-! One-step errors for the two series on the entire unbounded corner. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def q : ℝ := 1/22

theorem low_x (hm : 24 ≤ m) : reciprocal m ≤ 1/24 := by
  simpa only [Nat.cast_ofNat] using rec_cap hm (by decide)

theorem wave_bound (hr : 23 ≤ r) (j : ℕ) :
    |wave r j| ≤ (23/22:ℝ)^(j+1) := by
  obtain ⟨a,b⟩ := mean_bounds (by omega : 1 ≤ r) (j+1)
  have hy := rec_pos (by omega : 1 ≤ r)
  have hy' := rec_lt (by omega : 2 ≤ r)
  obtain ⟨c,d⟩ := geo_bounds hy.le hy' (j+1)
  rw [wave,abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg a,abs_of_nonneg c,abs_of_pos (by positivity : 0 < (j:ℝ)+1),
    div_le_iff₀ (by positivity)]
  refine (mul_le_of_le_one_left c b).trans (d.trans ?_)
  rw [Nat.cast_succ,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by exact one_div_nonneg.mpr (sub_nonneg.mpr hy'.le))
      (reciprocal_cap (low_y hr)) _) (by positivity)

theorem step_L (hr : 23 ≤ r) (hx : 0 ≤ x) (tx : x ≤ 1/24) (n : ℕ) :
    |logPart x r (n+1)-logPart x r n| ≤ 2*q^(n+1) := by
  have hy := rec_pos (by omega : 1 ≤ r)
  have a : |(reciprocal r)^(n+1)/(((n+1:ℕ):ℝ)+1)| ≤ q^(n+1) := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by simp; positivity)).trans
      (pow_le_pow_left₀ hy.le ((low_y hr).trans (by norm_num [q])) _)
  have b : |x^(n+1)*wave r n| ≤ q^(n+1) := by
    rw [abs_mul,abs_pow,abs_of_nonneg hx]
    refine (mul_le_mul (pow_le_pow_left₀ hx tx _) (wave_bound hr n)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [q]) _
  rw [show logPart x r (n+1)-logPart x r n = x^(n+1)*wave r n -
      (reciprocal r)^(n+1)/(((n+1:ℕ):ℝ)+1) by
        rw [logPart,logPart,sum_range_succ _ (n+1),sum_range_succ (fun j => x^(j+1)*wave r j) n]
        ring,
    two_mul]
  exact (abs_sub _ _).trans (add_le_add b a)

theorem step_H (hr : 23 ≤ r) (hx : 0 ≤ x) (tx : x ≤ 1/24) (n : ℕ) :
    |diffPart x r (n+1)-diffPart x r n| ≤ 24*((n:ℝ)+1)*q^(n+1) := by
  obtain ⟨a,b⟩ := geo_bounds hx (by linarith : x < 1) (n+1)
  have c : 1/(1-x) ≤ 24/23 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-x)]
    linarith
  have d : 0 < 1-x := by linarith
  have t := b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c _) (by positivity))
  rw [Nat.cast_succ] at t
  rw [diffPart,diffPart,sum_range_succ,add_sub_cancel_left,abs_mul,abs_mul,abs_pow,
    abs_of_nonneg hx,abs_of_nonneg a]
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hx tx _) (wave_bound hr n)
    (abs_nonneg _) (by positivity)) t a (by positivity)).trans (le_of_eq ?_)
  calc
    _ = 24*((n:ℝ)+1)*((1/24:ℝ)*(23/22)*(24/23))^(n+1) := by
      rw [mul_pow,mul_pow,pow_succ (1/24:ℝ)]
      ring
    _ = _ := by norm_num [q]

end Erdos1020.Slice.Parameters
end
end FileParamMajorant

/- Erdos1020General/ParamTail.lean -/
section FileParamTail
/-! Explicit rational remainders for both truncation orders. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def tailL (n : ℕ) := 2*q^(n+1)/(1-q)
def tailH (n : ℕ) := 24*q^(n+1)*(((n:ℝ)+1)/(1-q) + q/(1-q)^2)

theorem telescope_bound (f g : ℕ → ℝ) (l : ℝ) (h : Tendsto f atTop (𝓝 l))
    (p : ∀ i, 0 ≤ g i) (e : ∀ i, |f (i+1)-f i| ≤ g i-g (i+1)) (n : ℕ) :
    |l-f n| ≤ g n := by
  have t (j : ℕ) (hj : n ≤ j) : |f j-f n| ≤ g n-g j := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      refine (abs_sub_le (f (j+1)) (f j) (f n)).trans ?_
      linarith only [ih,e j]
  refine le_of_tendsto ((h.sub_const (f n)).abs) (eventually_atTop.2 ⟨n,fun j hj => ?_⟩)
  exact (t j hj).trans (sub_le_self _ (p j))

theorem log_tail (hm : 24 ≤ m) (hr : 23 ≤ r) (n : ℕ) :
    |logValue m r-logPart (reciprocal m) r n| ≤ tailL n := by
  have x := rec_pos (by omega : 1 ≤ m)
  refine telescope_bound _ _ _ (limit_L (by omega : 23 ≤ m) hr)
    (fun j => by norm_num [tailL,q]; positivity) (fun i => ?_) n
  refine (step_L hr x.le (low_x hm) i).trans (le_of_eq ?_)
  rw [tailL,tailL,pow_succ _ (i+1)]
  unfold q
  ring

theorem diff_tail (hm : 24 ≤ m) (hr : 23 ≤ r) (n : ℕ) :
    |deltaLog m r-diffPart (reciprocal m) r n| ≤ tailH n := by
  have x := rec_pos (by omega : 1 ≤ m)
  refine telescope_bound _ _ _ (limit_H hm hr)
    (fun j => by norm_num [tailH,q]; positivity) (fun i => ?_) n
  refine (step_H hr x.le (low_x hm) i).trans (le_of_eq ?_)
  rw [tailH,tailH,pow_succ _ (i+1),Nat.cast_succ]
  unfold q
  ring

def change (m r : ℕ) := (reciprocal m)^2*deltaLog m r

theorem diff_small (hm : 24 ≤ m) (hr : 23 ≤ r) : |deltaLog m r| < 2 := by
  have a := diff_tail hm hr 0
  rw [show diffPart (reciprocal m) r 0 = 0 by simp [diffPart],sub_zero] at a
  exact lt_of_le_of_lt a (by norm_num [tailH,q])

theorem change_small (hm : 24 ≤ m) (hr : 23 ≤ r) : |change m r| < 1/200 := by
  have x := rec_pos (by omega : 1 ≤ m)
  rw [change,abs_mul,abs_pow,abs_of_pos x]
  exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ x.le (low_x hm) 2)
    (diff_small hm hr).le (abs_nonneg _) (by positivity)) (by norm_num)

theorem tail_25 : tailL 25 < 1/2^90 ∧ tailH 25 < 1/2^90 := by
  norm_num [tailL,tailH,q]

end Erdos1020.Slice.Parameters
end
end FileParamTail

/- Erdos1020General/ParamExp.lean -/
section FileParamExp
/-! The geometric exponential tail used by the integer checker. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def expSeries (n : ℕ) (x : ℝ) := ∑ i ∈ range n, x^i/(i.factorial:ℝ)

def term (x : ℝ) (n : ℕ) := |x|^n/(n.factorial:ℝ)

theorem term_pos (x : ℝ) (n : ℕ) : 0 ≤ term x n := by unfold term; positivity

theorem exp_rough (h : |x|/(n.succ:ℝ) ≤ 1/2) :
    |Real.exp x-expSeries n x| ≤ term x n * 2 := by
  have hc : ‖(x:ℂ)‖/(n.succ:ℝ) ≤ 1/2 := by simpa using h
  unfold term expSeries
  convert Complex.exp_bound' hc using 1 <;> norm_cast

theorem exp_next (x : ℝ) (n : ℕ) :
    |Real.exp x-expSeries n x| ≤ |Real.exp x-expSeries (n+1) x| + term x n := by
  refine (abs_sub_le (Real.exp x) (expSeries (n+1) x) (expSeries n x)).trans ?_
  rw [expSeries,sum_range_succ,expSeries,add_sub_cancel_left,abs_div,abs_pow,
    abs_of_nonneg (show 0 ≤ (n.factorial:ℝ) from Nat.cast_nonneg _),term]

theorem term_step (h : |x|/(n.succ:ℝ) ≤ y) : term x (n+1) ≤ term x n*y := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (term_pos x n))
  rw [term,term,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring

theorem exp_round (hy : 0 ≤ y) (ty : y ≤ 1/2) (j : ℕ)
    (h : |x|/(n.succ:ℝ) ≤ y) :
    |Real.exp x-expSeries n x| ≤ term x n * (1/(1-y)+2*y^j) := by
  have p : 0 < 1-y := by linarith
  induction j generalizing n with
  | zero =>
    rw [pow_zero,mul_one]
    exact (exp_rough (h.trans ty)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (term_pos x n))
  | succ j ih =>
    have h' : |x|/((n+1).succ:ℝ) ≤ y := by
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (by exact_mod_cast (show n.succ ≤ (n+1).succ by omega))).trans h
    refine (exp_next x n).trans ((add_le_add_left (ih h') _).trans ?_)
    refine (add_le_add_left (mul_le_mul_of_nonneg_right (term_step h) (by positivity)) _).trans
      (le_of_eq ?_)
    rw [pow_succ]
    field_simp
    ring

theorem exp_tail (hy : 0 ≤ y) (ty : y ≤ 1/2) (h : |x|/(n.succ:ℝ) ≤ y) :
    |Real.exp x-expSeries n x| ≤ term x n / (1-y) := by
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one hy (by linarith : y < 1)
  have e := ge_of_tendsto'
    (((p.const_mul 2).const_add (1/(1-y))).const_mul (term x n))
    (fun j => exp_round hy ty j h)
  simpa only [mul_zero,add_zero,← div_eq_mul_one_div] using e

def expError : ℝ := 2^61 / (Nat.factorial 61:ℝ) / (1-2/62)

theorem exp_60 (h : |x| ≤ 2) : |Real.exp x-expSeries 61 x| ≤ expError := by
  refine (exp_tail (by norm_num : (0:ℝ) ≤ 2/62) (by norm_num)
    (?_ : |x|/((61:ℕ).succ:ℝ) ≤ 2/62)).trans ?_
  · norm_num
    linarith
  · unfold expError term
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity))
      (by norm_num)

end Erdos1020.Slice.Parameters
end
end FileParamExp

/- Erdos1020General/ParamRelative.lean -/
section FileParamRelative
/-! The exponential difference divided by its argument, including a zero argument. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def relSeries (n : ℕ) (x : ℝ) := ∑ i ∈ range n, x^i/((i+1).factorial:ℝ)
def tailG (n : ℕ) := (1/200:ℝ)^n/(1-1/200)

theorem rel_eq (n : ℕ) (x : ℝ) : expSeries (n+1) x = 1+x*relSeries n x := by
  rw [expSeries,sum_range_succ',relSeries,mul_sum,add_comm]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

theorem rel_tail (h : |x| ≤ 1/200) (n : ℕ) :
    |Real.exp x-(1+x*relSeries n x)| ≤ |x| * tailG n := by
  have a : |x|/((n+1).succ:ℝ) ≤ 1/200 :=
    (div_le_self (abs_nonneg x) (by rw [Nat.cast_succ]; simp; positivity)).trans h
  rw [← rel_eq]
  refine (exp_tail (by norm_num) (by norm_num) a).trans ?_
  rw [tailG,← mul_div_assoc,term]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have f : (1:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_pos (n+1)
  refine (div_le_self (by positivity) f).trans ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) h n) (abs_nonneg x)

theorem rel_residual (h : |x| ≤ 1/200) (n : ℕ) :
    ∃ g : ℝ, |g-relSeries n x| ≤ tailG n ∧ Real.exp x = 1+x*g := by
  by_cases z : x = 0
  · refine ⟨relSeries n x,?_,by simp [z]⟩
    rw [sub_self,abs_zero]
    unfold tailG
    exact div_nonneg (by positivity) (by norm_num)
  let g := (Real.exp x-1)/x
  have e : Real.exp x = 1+x*g := by unfold g; field_simp; ring
  refine ⟨g,?_,e⟩
  have a := rel_tail h n
  rw [e,add_sub_add_left_eq_sub,← mul_sub,abs_mul] at a
  exact le_of_mul_le_mul_left a (abs_pos.mpr z)

theorem tail_15 : tailG 15 < 1/2^90 := by norm_num [tailG]

def nest (x : ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1+x*nest x (i+1) n/((i:ℝ)+1)

theorem nest_sum (x : ℝ) (i n : ℕ) :
    nest x i n/(i.factorial:ℝ) =
      ∑ j ∈ range (n+1), x^j/((i+j).factorial:ℝ) := by
  induction n generalizing i with
  | zero => simp [nest]
  | succ n ih =>
    rw [nest,sum_range_succ',add_comm (∑ _j ∈ _, _),pow_zero,Nat.add_zero,add_div]
    congr 1
    have e : x * (nest x (i+1) n / ((i+1).factorial:ℝ)) =
        x * nest x (i+1) n / ((i:ℝ)+1) / (i.factorial:ℝ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,← mul_div_assoc,div_div]
    rw [← e,ih,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show i+1+j = i+(j+1) by omega,pow_succ']
    ring

theorem nest_exp (x : ℝ) (n : ℕ) : nest x 0 n = expSeries (n+1) x := by
  simpa only [expSeries,Nat.zero_add,Nat.factorial_zero,Nat.cast_one,div_one] using nest_sum x 0 n

theorem nest_rel (x : ℝ) (n : ℕ) : nest x 1 n = relSeries (n+1) x := by
  simpa only [relSeries,Nat.add_comm 1,Nat.factorial_one,Nat.cast_one,div_one] using nest_sum x 1 n

end Erdos1020.Slice.Parameters
end
end FileParamRelative

/- Erdos1020General/ParamPolynomial.lean -/
section FileParamPolynomial
/-! Evaluate the finite polynomials without the rank or a sum over labels. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def faul (y : ℝ) (j : ℕ) : ℝ :=
  (1-∑ a ∈ range j, if _h : a < j then
    (j+1).choose a * y^(j-a)*faul y a else 0) / ((j:ℝ)+1)
termination_by j

theorem faul_eq (y : ℝ) (j : ℕ) :
    faul y j =
      (1-∑ a ∈ range j, (j+1).choose a * y^(j-a)*faul y a) / ((j:ℝ)+1) := by
  rw [faul]
  congr 2
  exact sum_congr rfl fun a ha => dite_eq_left (mem_range.mp ha)

theorem faul_mean (hr : 1 ≤ r) (j : ℕ) :
    faul (reciprocal r) j = powerMean r j := by
  induction j using Nat.strong_induction_on with
  | ind j ih => -- case name in Lean 4.36
    rw [faul_eq,power_step hr]
    congr 2
    exact sum_congr rfl fun a ha => by rw [ih a (mem_range.mp ha)]

def coeff (y : ℝ) (j : ℕ) :=
  (-1:ℝ)^(j+1+1) * faul y (j+1) * geo y (j+1) / ((j:ℝ)+1)

def horner (x : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => a k + x*horner x a (k+1) i

theorem horner_sum (x : ℝ) (a : ℕ → ℝ) (k n : ℕ) :
    horner x a k n = ∑ j ∈ range n, x^j * a (k+j) := by
  induction n generalizing k with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,sum_range_succ',pow_zero,one_mul,Nat.add_zero,add_comm (a _),
      mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ',← mul_assoc,show k+1+j = k+(j+1) by omega]

def L (x y : ℝ) (n : ℕ) :=
  -(∑ j ∈ range (n+1), y^j/((j:ℝ)+1)) + x*horner x (coeff y) 0 n

def H (x y : ℝ) (n : ℕ) :=
  horner x (fun j => coeff y j*geo x (j+1)) 0 n

theorem L_eq (hr : 1 ≤ r) (x : ℝ) (n : ℕ) :
    L x (reciprocal r) n = logPart x r n := by
  simp only [L,logPart,horner_sum,Nat.zero_add,coeff,faul_mean hr,wave,mul_sum,pow_succ',
    mul_assoc]

theorem H_eq (hr : 1 ≤ r) (x : ℝ) (n : ℕ) :
    H x (reciprocal r) n = diffPart x r n := by
  simp only [H,diffPart,horner_sum,Nat.zero_add,coeff,faul_mean hr,wave,mul_assoc]

end Erdos1020.Slice.Parameters
end
end FileParamPolynomial

/- Erdos1020General/ParamCorner.lean -/
section FileParamCorner
/-! Pointwise constants for the corner, simultaneously for both adjacent weights. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

structure Errors where
  l : ℝ
  h : ℝ
  g : ℝ

def Errors.within (e : Errors) (a b c : ℝ) :=
  |e.l| ≤ a ∧ |e.h| ≤ b ∧ |e.g| ≤ c

def corner (direct : Bool) (x y : ℝ) (n t : ℕ) (e : Errors) :=
  let d := Real.exp (L x y n + e.l)
  let h := H x y n + e.h
  let z := x^2*h
  let g := relSeries t z + e.g
  let D := if direct then d*Real.exp z else d*(1+z*g)
  pack x y d D (d*h*g)

theorem restore_log (hm : 24 ≤ m) (hr : 23 ≤ r) :
    Real.exp (logValue m r) = failure (m+1) r :=
  Real.exp_log (failure_pos (by omega) (by omega))

theorem restore_change (hm : 24 ≤ m) (hr : 23 ≤ r) :
    failure (m+1) r * Real.exp (change m r) = failure m r := by
  have p := rec_pos (by omega : 1 ≤ m)
  have f := restore_log hm hr
  rw [← f,← Real.exp_add,change,deltaLog,mul_div_cancel₀ _ (by positivity),add_sub_cancel,
      Real.exp_log (failure_pos (by omega) (by omega))]

theorem corner_pair (hm : 24 ≤ m) (hr : 23 ≤ r) (n t : ℕ) :
    ∃ e : Errors, e.within (tailL n) (tailH n) (tailG t) ∧
      ∀ direct, corner direct (reciprocal m) (reciprocal r) n t e = targetPair m r := by
  let a := logValue m r - logPart (reciprocal m) r n
  let b := deltaLog m r - diffPart (reciprocal m) r n
  obtain ⟨g,c,d⟩ := rel_residual (change_small hm hr).le t
  refine ⟨⟨a,b,g-relSeries t (change m r)⟩,⟨log_tail hm hr n,diff_tail hm hr n,c⟩,?_⟩
  have f := restore_change hm hr
  have u : failure (m+1) r * (1+change m r*g) = failure m r := by rw [← d,f]
  have z : failure m r - failure (m+1) r =
      (reciprocal m)^2*(failure (m+1) r*deltaLog m r*g) := by
    unfold change at u
    linarith only [u]
  have l : L (reciprocal m) (reciprocal r) n + a = logValue m r := by
    rw [L_eq (by omega)]; unfold a; ring
  have h : H (reciprocal m) (reciprocal r) n + b = deltaLog m r := by
    rw [H_eq (by omega)]; unfold b; ring
  have v : relSeries t (change m r) + (g-relSeries t (change m r)) = g := by ring
  have s : (reciprocal m)^2 * deltaLog m r = change m r := rfl
  intro direct
  cases direct <;> simp only [corner,l,h,restore_log hm hr,s,v,ite_true,Bool.false_eq_true,
    ite_false,f,u] <;> exact pack_eq (by omega) (by omega) z

def prec : ℝ := 1/2^90

set_option maxRecDepth 4096 in -- Lean 4.36
theorem corner_25 (hm : 24 ≤ m) (hr : 23 ≤ r) :
    ∃ e : Errors, e.within prec prec prec ∧
      corner true (reciprocal m) (reciprocal r) 25 15 e = targetPair m r := by
  obtain ⟨e,⟨a,b,c⟩,h⟩ := corner_pair hm hr 25 15
  exact ⟨e,⟨a.trans tail_25.1.le,b.trans tail_25.2.le,c.trans tail_15.le⟩,h true⟩

theorem corner_36 (hm : 24 ≤ m) (hr : 23 ≤ r) :
    ∃ e : Errors, e.within (tailL 36) (tailH 36) (tailG 24) ∧
      corner false (reciprocal m) (reciprocal r) 36 24 e = targetPair m r := by
  obtain ⟨e,h,p⟩ := corner_pair hm hr 36 24
  exact ⟨e,h,p false⟩

end Erdos1020.Slice.Parameters
end
end FileParamCorner

/- Erdos1020General/ParamInputs.lean -/
section FileParamInputs
/-! All seven parameter inputs in each of the four domain types. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

structure Inputs where
  x : ℝ
  y : ℝ
  b : ℝ
  B : ℝ
  change : ℝ
  bt : ℝ
  Bt : ℝ

def exactInputs (m r : ℕ) : Inputs :=
  ⟨reciprocal m,reciprocal r,lowWeight (m+1) r,lowWeight m r,gap m r,
    lowWeight (m+1) (r-1),lowWeight m (r-1)⟩

def join (x y : ℝ) (high low : ℝ × ℝ × ℝ) : Inputs :=
  ⟨x,y,high.1,high.2.1,high.2.2,low.1,low.2.1⟩

def point (k r : ℕ) :=
  weight (reciprocal r) (smallerChoice (k*r-1) (k-1) r)

theorem point_eq (hk : 2 ≤ k) (hr : 2 ≤ r) : point k r = lowWeight k r := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact point_weight (by omega) hr

def fixed (m r : ℕ) : Inputs :=
  let b := point (m+1) r
  let B := point m r
  ⟨reciprocal m,reciprocal r,b,B,(B-b)*((m:ℝ)-reciprocal r),point (m+1) (r-1),point m (r-1)⟩

def lineX (x : ℝ) (r : ℕ) :=
  join x (reciprocal r) (pairAtX x r) (pairAtX x (r-1))

def lineY (y : ℝ) (m : ℕ) :=
  join (reciprocal m) y (pairAtY y m) (pairAtY (y/(1-y)) m)

def rectangle (direct : Bool) (x y : ℝ) (n t : ℕ) (u v : Errors) :=
  join x y (corner direct x y n t u) (corner direct x (y/(1-y)) n t v)

theorem fixed_eq (hm : 2 ≤ m) (hr : 3 ≤ r) : fixed m r = exactInputs m r := by
  have t := (show 2 ≤ r-1 by omega)
  have s := (show 2 ≤ r by omega)
  have k := (show 2 ≤ m+1 by omega)
  simp only [fixed,point_eq hm t,point_eq hm s,point_eq k t,point_eq k s,exactInputs,
    gap,← inv_rate hm s,← div_eq_mul_one_div]

theorem lineX_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    lineX (reciprocal m) r = exactInputs m r := by
  rw [lineX,pairAtX_eq hm (by omega),pairAtX_eq hm (by omega)]
  rfl

theorem lineY_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    lineY (reciprocal r) m = exactInputs m r := by
  rw [lineY,← rec_prev (by omega),pairAtY_eq hm (by omega),pairAtY_eq hm (by omega)]
  rfl

theorem rectangle_direct (hm : 24 ≤ m) (hr : 24 ≤ r) :
    ∃ u v : Errors, u.within prec prec prec ∧ v.within prec prec prec ∧
      rectangle true (reciprocal m) (reciprocal r) 25 15 u v = exactInputs m r := by
  obtain ⟨u,hu,eu⟩ := corner_25 hm (by omega : 23 ≤ r)
  obtain ⟨v,hv,ev⟩ := corner_25 hm (by omega : 23 ≤ r-1)
  refine ⟨u,v,hu,hv,?_⟩
  rw [rectangle,← rec_prev (by omega),eu,ev]
  rfl

theorem rectangle_integer (hm : 24 ≤ m) (hr : 24 ≤ r) :
    ∃ u v : Errors, u.within (tailL 36) (tailH 36) (tailG 24) ∧
      v.within (tailL 36) (tailH 36) (tailG 24) ∧
      rectangle false (reciprocal m) (reciprocal r) 36 24 u v = exactInputs m r := by
  obtain ⟨u,hu,eu⟩ := corner_36 hm (by omega : 23 ≤ r)
  obtain ⟨v,hv,ev⟩ := corner_36 hm (by omega : 23 ≤ r-1)
  refine ⟨u,v,hu,hv,?_⟩
  rw [rectangle,← rec_prev (by omega),eu,ev]
  rfl

end Erdos1020.Slice.Parameters
end
end FileParamInputs

/- Erdos1020General/WireSource.lean -/
section FileWireSource
/-! Primitive real variables and the range on which all the symbolic expressions are read. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

structure Vars where
  m : ℝ
  r : ℝ
  b : ℝ
  B : ℝ
  bt : ℝ
  Bt : ℝ

def source (m r : ℕ) : Vars :=
  ⟨m,r,lowWeight (m+1) r,lowWeight m r,lowWeight (m+1) (r-1),lowWeight m (r-1)⟩

def fromInputs (i : Inputs) : Vars := ⟨1/i.x,1/i.y,i.b,i.B,i.bt,i.Bt⟩

def Inside (t : ℝ) := 0 < t ∧ t < 1

structure Safe (s : Vars) : Prop where
  hm : 2 ≤ s.m
  hr : 3 ≤ s.r
  b : Inside s.b
  B : Inside s.B
  bt : Inside s.bt
  Bt : Inside s.Bt

theorem inside (hk : 2 ≤ k) (hr : 2 ≤ r) : Inside (lowWeight k r) := by
  exact ⟨low_pos hk hr,sub_pos.mp (up_pos hk hr)⟩

theorem safe (hm : 2 ≤ m) (hr : 3 ≤ r) : Safe (source m r) := by
  refine ⟨?_,?_,inside (by omega) (by omega),inside hm (by omega),
    inside (by omega) (by omega),inside hm (by omega)⟩
  · exact (show (2:ℝ) ≤ m by exact_mod_cast hm)
  exact (show (3:ℝ) ≤ r by exact_mod_cast hr)

theorem source_eq (m r : ℕ) : fromInputs (exactInputs m r) = source m r := by
  simp [fromInputs,exactInputs,reciprocal,source]

def Vars.N (s : Vars) := (s.m+1)*s.r-1
def Vars.rho (s : Vars) := s.r / (s.N-s.r)
def Vars.fac (s : Vars) := (s.N-1)/(s.N-s.r)
def Vars.lower (s : Vars) := (s.r-1)/(s.N-s.r-1)
def Vars.higher (s : Vars) := s.lower*((s.r-2)/(s.N-s.r-2))

structure Space (n m r : ℕ) : Prop where
  hm : 2 ≤ m
  hr : 3 ≤ r
  size : n = (m+1)*r-1

namespace Space
variable (p : Space n m r)
include p

theorem ground : (n:ℝ) = (source m r).N := by
  have a := p.hm
  have b := p.hr
  have c : 1 ≤ (m+1)*r := Nat.mul_pos (by omega) (by omega)
  rw [p.size,Nat.cast_sub c,Nat.cast_mul,Nat.cast_succ,Nat.cast_one]
  rfl

theorem room : 8 ≤ n ∧ 5 ≤ n-r ∧ 6 ≤ n-m := by
  have h := p.hm
  have g := p.hr
  have a := Nat.mul_le_mul_right r h
  have b := Nat.mul_le_mul_left m g
  have c := p.size
  rw [Nat.succ_mul] at c
  omega

theorem rho_eq : rate n r = (source m r).rho := by
  have a := p.room
  rw [rate,Nat.cast_sub (by omega : r ≤ n),p.ground]
  rfl

theorem fac_eq : inflation n r = (source m r).fac := by
  rw [inflation,p.ground]
  rfl

theorem lo_eq : lo r (n-r) = (source m r).lower := by
  have a := p.room
  have b := p.hr
  rw [lo,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_sub (by omega : 1 ≤ n-r),
    Nat.cast_sub (by omega : r ≤ n),Nat.cast_one,p.ground]
  rfl

theorem hi_eq : hi r (n-r) = (source m r).higher := by
  have a := p.room
  have b := p.hr
  rw [hi,p.lo_eq,Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_sub (by omega : 2 ≤ n-r),
    Nat.cast_sub (by omega : r ≤ n),Nat.cast_ofNat,p.ground]
  rfl

theorem change_eq : (exactInputs m r).change = ((source m r).B-(source m r).b)/(source m r).rho := by
  rw [← p.rho_eq,p.size]
  rfl

end Space

end Erdos1020.Slice.Traces.Moments.Wire
end
end FileWireSource

/- Erdos1020General/WireWeights.lean -/
section FileWireWeights
/-! Recover the eight failure probabilities and both selector increments from the four weights. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

def avoidAt (s b : ℝ) := b*(s-1)/(s-1+b)
def failAt (s b : ℝ) := s*b/(s-1+b)

theorem avoidAt_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    failure k r = avoidAt r (lowWeight k r) := by
  have h := Weights.normalized hk hr
  have p := low_pos hk hr
  have q := failure_pos hk hr
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  unfold avoidAt
  field_simp at h ⊢
  linarith only [h]

theorem failAt_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    lowerFail k r = failAt r (lowWeight k r) := by
  have h := fail_eq hk hr
  rw [avoidAt_eq hk hr,avoidAt] at h
  have p := low_pos hk hr
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  unfold failAt
  apply mul_left_cancel₀ a.ne'
  field_simp at h ⊢
  linarith only [h]

theorem omit_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    eMin (m+1) r = failAt r (lowWeight (m+1) r) - avoidAt r (lowWeight (m+1) r) := by
  have k : 2 ≤ m+1 := by omega
  have s : 2 ≤ r := by omega
  rw [← failure_ratio k s,← avoidAt_eq k s,← failAt_eq k s,lowerFail]

def Vars.jump (s : Vars) :=
  let d := avoidAt (s.r-1) s.bt
  d + d*(s.r-1)/(s.m*(s.r-2))

def Vars.linkJump (s : Vars) :=
  let d := failAt (s.r-1) s.bt
  d + d*(s.r-2)/(s.m*(s.r-2)+1)

theorem jump_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    newUpper m (r-1) = (source m r).jump := by
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have h := upper_price_jump hm t
  have a : 0 < (r:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < r by omega))
  have b : 0 < (r:ℝ)-1 := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,show 1-1/((r:ℝ)-1) =
    ((r:ℝ)-2)/((r:ℝ)-1) by field_simp; ring] at h
  simp only [Vars.jump,source]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ r),← avoidAt_eq k t,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  field_simp at h ⊢
  linarith only [h]

theorem linkJump_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    newLower m (r-1) = (source m r).linkJump := by
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have h := lower_price_jump hm t
  have a : 0 < (r:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < r by omega))
  have b : 0 < (r:ℝ)-1 := by linarith
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,xParam,
    show 1-1/((r:ℝ)-1)+1/(m:ℝ)*(1/(r-1)) =
      (m*(r-2)+1)/((m:ℝ)*(r-1)) by field_simp; ring] at h
  simp only [Vars.linkJump,source]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ r),← failAt_eq k t,Nat.cast_one]
  field_simp at h ⊢
  linarith only [h]

def Vars.singleton (s : Vars) :=
  s.m*(s.r-1)/(s.m*(s.r-1)+1) * failAt s.r s.b

theorem single_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    feeLow m r = (source m r).singleton := by
  rw [feeLow,failAt_eq (by omega) (by omega)]
  rfl

end Erdos1020.Slice.Traces.Moments.Wire
end
end FileWireWeights

/- Erdos1020General/WireSample.lean -/
section FileWireSample
/-! The polynomial falling factorial is valid even when a requested sample is too small. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

def falling (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (x-j)*falling x j

theorem falling_eq (a j : ℕ) : falling (a:ℝ) j = a.descFactorial j := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases h : j ≤ a
    · rw [Nat.cast_sub h]
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : a < j),Nat.cast_zero,mul_zero,
      mul_zero]

theorem falling_pos (hj : j ≤ n) : 0 < falling (n:ℝ) j := by
  rw [falling_eq]
  exact_mod_cast Nat.descFactorial_pos.mpr hj

inductive Pop where
  | all | off | tail
  deriving DecidableEq, Repr

def Pop.size (n m r : ℕ) : Pop → ℕ
  | .all => n
  | .off => n-r
  | .tail => (m+1)*(r-1)

def Pop.count (s : Vars) : Pop → ℝ
  | .all => s.N
  | .off => s.N-s.r
  | .tail => s.N-s.m

def Pop.maxOrder : Pop → ℕ
  | .all => 8
  | .off | .tail => 4

def Pop.prob (s : Vars) (a : Pop) (i j : ℕ) :=
  falling (s.r-i) j / falling (a.count s) j

namespace Space
variable (p : Space n m r)
include p

theorem tail : (m+1)*(r-1) = n-m := by
  have a := p.size
  have b := p.hr
  have e := Nat.mul_le_mul_left (m+1) b
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem check_order (a : Pop) : a.maxOrder ≤ a.size n m r := by
  have h := p.room
  cases a <;> simp only [Pop.maxOrder,Pop.size,p.tail] <;> omega

theorem count_eq (a : Pop) : a.count (source m r) = (a.size n m r:ℝ) := by
  have h := p.room
  cases a with
  | all => exact p.ground.symm
  | off =>
    rw [Pop.count,Pop.size,Nat.cast_sub (by omega : r ≤ n),p.ground]
    rfl
  | tail =>
    rw [Pop.count,Pop.size,p.tail,Nat.cast_sub (by omega : m ≤ n),p.ground]
    rfl

theorem prob_eq (a : Pop) (hi : i ≤ 2) (j : ℕ) :
    inclusionProb (a.size n m r) (r-i) j = a.prob (source m r) i j := by
  have h := p.hr
  rw [inclusionProb,Pop.prob,p.count_eq,falling_eq,
    show (source m r).r - i = ((r-i:ℕ):ℝ) from (Nat.cast_sub (by omega : i ≤ r)).symm,
    falling_eq]

theorem denominator (a : Pop) (hj : j ≤ a.maxOrder) :
    0 < falling (a.count (source m r)) j := by
  rw [p.count_eq]
  exact falling_pos (hj.trans (p.check_order a))

theorem outside (a : Pop) (hi : i ≤ 2) (hj : r-i < j) :
    a.prob (source m r) i j = 0 := by
  rw [← p.prob_eq a hi,inclusionProb,Nat.descFactorial_eq_zero_iff_lt.mpr hj,
    Nat.cast_zero,zero_div]

end Space

theorem small_guard : falling (8:ℝ) 8 = 40320 ∧ falling (8:ℝ) 9 = 0 ∧
    falling (5:ℝ) 4 = 120 ∧ falling (6:ℝ) 4 = 360 ∧ falling (3:ℝ) 8 = 0 := by
  norm_num [falling]

end Erdos1020.Slice.Traces.Moments.Wire
end
end FileWireSample

/- Erdos1020General/WireAreas.lean -/
section FileWireAreas
/-! The same five cases cover three and four rows together, the finite table, lines and corner. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

inductive Area where
  | four | grid | x | y | corner
  deriving DecidableEq, Repr

def area (m r : ℕ) : Area :=
  if m ≤ 3 then .four else if 24 ≤ m then
    if 24 ≤ r then .corner else .x
  else if 24 ≤ r then .y else .grid

def Area.minimum (a : Area) (s : Vars) : ℝ :=
  if a = .four then 1/25 else 1/(2*(s.m+1))

def Area.away : Area → ℝ
  | .four => 1/30
  | .corner | .y => 1/20
  | _ => 1/25

def Area.multiplier (a : Area) : ℝ := if a = .four then 1 else 3/4

def Area.floor (a : Area) : ℝ := if a = .corner then 1/16 else 1/1000

theorem area_four : area m r = .four ↔ m ≤ 3 := by
  unfold area
  split_ifs <;> simp_all

theorem area_corner : area m r = .corner ↔ 25 ≤ m+1 ∧ 24 ≤ r := by
  unfold area
  split_ifs <;> simp <;> omega

theorem pi_eq : piMin m = (area m r).minimum (source m r) := by
  simp only [Area.minimum,area_four,source,piMin]

theorem away_eq : awayMin m r = (area m r).away := by
  unfold awayMin area
  split_ifs <;> rfl

theorem amplitude_eq : amplitude m = (area m r).multiplier := by
  simp only [amplitude,Area.multiplier,area_four]

theorem floor_eq : floorV (m+1) r = (area m r).floor := by
  simp only [floorV,Area.floor,area_corner]

def Vars.edge (s : Vars) := failAt s.r s.b - avoidAt s.r s.b

def Vars.left (s : Vars) : Region → ℝ
  | .middle => s.edge+1/10
  | .far => s.edge+3/10
  | _ => s.edge

def Vars.right (s : Vars) : Region → ℝ
  | .middle => s.edge+3/10
  | .far => 61/100
  | _ => s.edge+1/10

def Vars.star (s : Vars) :=
  let x := 1/s.m
  let y := 1/s.r
  let a := 1+x*(1-y)
  let d := avoidAt s.r s.b
  let f := failAt s.r s.b
  let c := (a-x*y)/(a-x)*(d+s.B*y*f-s.B*y*f*a)/s.b
  (a-x)/(a*(a-x*y))*c^2*(1+y/((1+x)*(1-y)))

def Vars.low (s : Vars) (a : Area) : Region → ℝ
  | .low => a.floor
  | .high => 11/10*s.star
  | .small | .medium | .large => 17/20*s.star
  | _ => 1/1000

def Vars.high (s : Vars) : Region → ℝ
  | .low => 17/20*s.star
  | .small | .medium | .large => 11/10*s.star
  | _ => 9/4

theorem left_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    eLo (m+1) r z = (source m r).left z := by
  cases z <;> simp only [eLo,omit_eq hm hr,Vars.left,Vars.edge,source]

theorem right_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    eHi (m+1) r z = (source m r).right z := by
  cases z <;> simp only [eHi,omit_eq hm hr,Vars.right,Vars.edge,source]

theorem star_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (coordinates (m+1) r (∅ : Family ((m+1)*r-1)) (fun _ => 0)).vStar =
      (source m r).star := by
  have k := (show 2 ≤ m+1 by omega)
  have t := (show 2 ≤ r by omega)
  simp only [Vars.star,source,coordinates,Nat.add_sub_cancel,← avoidAt_eq k t,← failAt_eq k t,
    lowerFail]

theorem low_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    vLo (m+1) r z = (source m r).low (area m r) z := by
  cases z <;> simp only [vLo,floor_eq,star_eq hm hr,Vars.low]

theorem high_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    vHi (m+1) r z = (source m r).high z := by
  cases z <;> simp only [vHi,star_eq hm hr,Vars.high]

end Erdos1020.Slice.Traces.Moments.Wire
end
end FileWireAreas

/- Erdos1020General/WireCaps.lean -/
section FileWireCaps
/-! The three scalar tests for using the reduced absolute bounds on a piece. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

def Vars.scale (s : Vars) := s.N/(s.N-s.r+1)

def Vars.positive (s : Vars) (z : Region) :=
  s.fac*(s.B-(s.B-s.b)*(1-s.right z))/s.b -
    s.fac*s.B*(1/s.r)*(1-(1-s.b)*(1-s.left z))*s.scale/s.b

def Vars.negative (s : Vars) (z : Region) :=
  let c := (1-s.B+s.B*(1/s.r))*(1-s.b)*s.scale
  s.fac*(1-s.B+(s.B-s.b-c)*(1-s.right z))/s.b

def Vars.energy (s : Vars) (z : Region) :=
  ((1-s.b)*s.b+(s.B-s.b)^2)*(1-s.left z)/(s.b*s.b)

def Vars.tests (s : Vars) (z : Region) (C V : ℝ) :=
  s.positive z ≤ C ∧ s.negative z ≤ C ∧ (s.high z ≤ V ∨ s.energy z ≤ V)

namespace Space
variable (p : Space n m r)
include p

theorem scale_eq : siteScale n r = (source m r).scale := by
  rw [siteScale,extensions,p.ground]
  rfl

theorem positive_eq (z : Region) :
    Moments.topCap n m r z = (source m r).positive z := by
  rw [Moments.topCap,posCap,left_eq p.hm p.hr,right_eq p.hm p.hr,p.fac_eq,p.scale_eq,
    upWeight,upWeight,sub_sub_cancel]
  rfl

theorem negative_eq (z : Region) :
    baseCap n m r z = (source m r).negative z := by
  rw [baseCap,negCap,siteSlope,right_eq p.hm p.hr,p.fac_eq,p.scale_eq,upWeight,upWeight]
  rfl

theorem maximum_eq (z : Region) :
    vCap m r (eLo (m+1) r z) = (source m r).energy z := by
  rw [vCap,left_eq p.hm p.hr]
  rfl

theorem sharper_iff (z : Region) (C V : ℝ) :
    Sharpen n m r z C V ↔ (source m r).tests z C V := by
  rw [Vars.tests,← p.positive_eq,← p.negative_eq,← p.maximum_eq,← high_eq p.hm p.hr]
  exact ⟨fun h => ⟨h.pos,h.neg,h.variance⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem caps_iff (z : Region) :
    CheckedCaps m r z ↔ (area m r ≠ .four →
      (source m r).tests z (Draw.values (m+1) r z).cap (Draw.values (m+1) r z).variance) := by
  rw [← p.sharper_iff,Ne,area_four,show ¬m ≤ 3 ↔ 4 ≤ m by omega,p.size]
  rfl

end Space

end Erdos1020.Slice.Traces.Moments.Wire
end
end FileWireCaps

/- Erdos1020General/WireKeys.lean -/
section FileWireKeys
/-! The complete alphabet of named scalar expressions in the comparison. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Wire
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

inductive Key where
  | m | r | N | b | B | bt | Bt | rho | fac | lo | hi
  | D | E | Dm | Fm | dk | fk | dm | fm | newUpper | newLower | T1
  | eStar | eLo | eHi | vLo | vHi | Cu | Ju | Vmax
  | baseRate | highRate | piMin | awayMin | amplitude
  deriving DecidableEq, Repr

def Area.wide : Area → Bool
  | .corner | .x => true
  | _ => false

theorem wide_eq : wideSplit (m+1) = (area m r).wide := by
  unfold area wideSplit
  split_ifs <;> simp [Area.wide] <;> omega

def original (n m r : ℕ) (z : Region) : Key → ℝ
  | .m => m
  | .r => r
  | .N => n
  | .b => lowWeight (m+1) r
  | .B => lowWeight m r
  | .bt => lowWeight (m+1) (r-1)
  | .Bt => lowWeight m (r-1)
  | .rho => rate n r
  | .fac => inflation n r
  | .lo => lo r (n-r)
  | .hi => hi r (n-r)
  | .D => failure (m+1) r
  | .E => lowerFail (m+1) r
  | .Dm => failure m r
  | .Fm => lowerFail m r
  | .dk => failure (m+1) (r-1)
  | .fk => lowerFail (m+1) (r-1)
  | .dm => failure m (r-1)
  | .fm => lowerFail m (r-1)
  | .newUpper => newUpper m (r-1)
  | .newLower => newLower m (r-1)
  | .T1 => feeLow m r
  | .eStar => eMin (m+1) r
  | .eLo => eLo (m+1) r z
  | .eHi => eHi (m+1) r z
  | .vLo => vLo (m+1) r z
  | .vHi => vHi (m+1) r z
  | .Cu => Moments.topCap n m r z
  | .Ju => baseCap n m r z
  | .Vmax => vCap m r (eLo (m+1) r z)
  | .baseRate => baseRate (wideSplit (m+1)) z
  | .highRate => highRate (wideSplit (m+1)) z
  | .piMin => piMin m
  | .awayMin => awayMin m r
  | .amplitude => amplitude m

def numeric (s : Vars) (a : Area) (z : Region) : Key → ℝ
  | .m => s.m
  | .r => s.r
  | .N => s.N
  | .b => s.b
  | .B => s.B
  | .bt => s.bt
  | .Bt => s.Bt
  | .rho => s.rho
  | .fac => s.fac
  | .lo => s.lower
  | .hi => s.higher
  | .D => avoidAt s.r s.b
  | .E => failAt s.r s.b
  | .Dm => avoidAt s.r s.B
  | .Fm => failAt s.r s.B
  | .dk => avoidAt (s.r-1) s.bt
  | .fk => failAt (s.r-1) s.bt
  | .dm => avoidAt (s.r-1) s.Bt
  | .fm => failAt (s.r-1) s.Bt
  | .newUpper => s.jump
  | .newLower => s.linkJump
  | .T1 => s.singleton
  | .eStar => s.edge
  | .eLo => s.left z
  | .eHi => s.right z
  | .vLo => s.low a z
  | .vHi => s.high z
  | .Cu => s.positive z
  | .Ju => s.negative z
  | .Vmax => s.energy z
  | .baseRate => baseRate a.wide z
  | .highRate => highRate a.wide z
  | .piMin => a.minimum s
  | .awayMin => a.away
  | .amplitude => a.multiplier

theorem Space.numeric (p : Space n m r) (z : Region) (key : Key) :
    original n m r z key = Wire.numeric (source m r) (area m r) z key := by
  have hm := p.hm
  have hr := p.hr
  have hk : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have d : 2 ≤ r := by omega
  cases key with
  | m | r | b | B | bt | Bt => rfl
  | baseRate | highRate => simp only [original,Wire.numeric,← wide_eq]
  | N => exact p.ground
  | rho => exact p.rho_eq
  | fac => exact p.fac_eq
  | lo => exact p.lo_eq
  | hi => exact p.hi_eq
  | D => exact avoidAt_eq hk d
  | E => exact failAt_eq hk d
  | Dm => exact avoidAt_eq hm d
  | Fm => exact failAt_eq hm d
  | dk | fk | dm | fm =>
    simp only [original,Wire.numeric,source,avoidAt_eq hk t,avoidAt_eq hm t,
      failAt_eq hk t,failAt_eq hm t,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  | newUpper => exact jump_eq hm hr
  | newLower => exact linkJump_eq hm hr
  | T1 => exact single_eq hm hr
  | eStar => exact omit_eq hm hr
  | eLo => exact left_eq hm hr z
  | eHi => exact right_eq hm hr z
  | vLo => exact low_eq hm hr z
  | vHi => exact high_eq hm hr z
  | Cu => exact p.positive_eq z
  | Ju => exact p.negative_eq z
  | Vmax => exact p.maximum_eq z
  | piMin => exact pi_eq
  | awayMin => exact away_eq
  | amplitude => exact amplitude_eq

theorem Space.parameters (p : Space n m r) (z : Region) {w : Inputs}
    (h : w = exactInputs m r) :
    original n m r z = Wire.numeric (fromInputs w) (area m r) z := by
  rw [h,source_eq]
  exact funext (p.numeric z)

end Erdos1020.Slice.Traces.Moments.Wire
end
end FileWireKeys
