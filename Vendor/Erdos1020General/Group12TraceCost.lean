module

public import Vendor.Erdos1020General.Group11LabelFourth
public import Vendor.Erdos1020General.Group01TwinShift
public import Vendor.Erdos1020General.Definitions
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/TraceCost.lean -/
section FileTraceCost
/-! The two weights for the lift of the marked losses. In the notation
of Section 6, fee is x times ξ, keep is c, and adj is j. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n}

def dOff (m r : ℕ) := (1-1/(r:ℝ)-xParam m)*lowerFail m r
def eOff (m r : ℕ) := (1-xParam m)*lowerFail m r
def fee (m r : ℕ) := xParam m * ((1-1/(r:ℝ)*lowerFail m r)/(1-1/(r:ℝ)))
def keep (m r : ℕ) :=
  (1-lowerFail m r)*(1-xParam m/(1-1/(r:ℝ)))/(1-lowerFail (m+1) r)
def adj (m r : ℕ) := (1-eOff m r)/(1-lowerFail (m+1) r)

theorem weight_identity (hm : 2 ≤ m) (hr : 2 ≤ r) :
    upWeight m r * failure m r = lowWeight m r * (1-lowerFail m r) := by
  rw [lowerFail,sub_sub_cancel,up_eq hm hr,lowWeight]
  ring

theorem denom (hr : 3 ≤ r) : 2/3 ≤ 1-1/(r:ℝ) := by
  have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3)
    (show (3:ℝ) ≤ r by exact_mod_cast hr)
  linarith only [t]

theorem keep_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    upWeight m r*dOff m r = lowWeight m r * keep m r * (1-lowerFail (m+1) r) := by
  have a := weight_identity hm (show 2 ≤ r by omega)
  have e : 0 < 1-lowerFail (m+1) r := sub_pos.mpr (lower_lt (by omega) (by omega))
  have t : 0 < 1-1/(r:ℝ) := lt_of_lt_of_le (by norm_num) (denom hr)
  have u := congrArg (· * (1-xParam m/(1-1/(r:ℝ)))) a
  rw [fail_eq hm (by omega)] at u
  rw [dOff,keep,← mul_div_assoc,div_mul_cancel₀ _ e.ne']
  rw [← mul_assoc (lowWeight m r),← u]
  generalize 1/(r:ℝ) = y at t ⊢
  field_simp

theorem adj_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    adj m r * (1-lowerFail (m+1) r) = 1-eOff m r :=
  div_mul_cancel₀ _ (sub_pos.mpr (lower_lt (by omega) hr)).ne'

theorem adj_diff (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (adj m r-keep m r)*(1-lowerFail (m+1) r) = fee m r := by
  have e : 0 < 1-lowerFail (m+1) r := sub_pos.mpr (lower_lt (by omega) (by omega))
  have t : 0 < 1-1/(r:ℝ) := lt_of_lt_of_le (by norm_num) (denom hr)
  rw [sub_mul,adj_eq hm (by omega),keep,div_mul_cancel₀ _ e.ne',eOff,fee]
  generalize 1/(r:ℝ) = y at t ⊢
  field_simp
  ring

theorem budget_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    upWeight m r*dOff m r + lowWeight m r*eOff m r =
      lowWeight m r*(1-fee m r) := by
  have a := adj_diff hm hr
  rw [sub_mul,adj_eq hm (by omega)] at a
  rw [keep_eq hm hr]
  linarith only [congrArg (lowWeight m r * ·) a]

theorem keep_range (hm : 2 ≤ m) (hr : 3 ≤ r) :
    0 ≤ keep m r ∧ keep m r ≤ 1 ∧ keep m r*lowerFail (m+1) r ≤ eOff m r := by
  have t := show 0 < 1-1/(r:ℝ) from lt_of_lt_of_le (by norm_num) (denom hr)
  have s : 2 ≤ m := by omega
  have b : 2 ≤ r := by omega
  have e := lower_drop s b
  have p := lower_pos s b
  have u := lower_lt s b
  have x := x_half s
  have z := (x_pos s).le
  have l : 0 ≤ 1-xParam m/(1-1/(r:ℝ)) :=
    sub_nonneg.mpr ((div_le_iff₀ t).mpr (by linarith only [x,denom hr]))
  have q : 1-xParam m/(1-1/(r:ℝ)) ≤ 1-xParam m :=
    sub_le_sub_left ((le_div_iff₀ t).mpr
      (mul_le_of_le_one_right z (sub_le_self _ (by positivity)))) _
  have bound : keep m r ≤ 1-xParam m := by
    rw [keep,div_le_iff₀ (by linarith only [e,u])]
    rw [mul_comm (1-xParam m)]
    exact mul_le_mul (sub_le_sub_left e 1) q l (by linarith only [e,u])
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr u.le) l) (by linarith only [e,u]),
    bound.trans (sub_le_self _ z),?_⟩
  exact mul_le_mul bound e (lower_pos (by omega) b).le (by linarith only [x])

end Erdos1020.Slice.Traces
end
end FileTraceCost

/- Erdos1020General/TraceFee.lean -/
section FileTraceFee
/-! Uniform numerical constants on the exterior population. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n}

theorem inv15 (hm : 15 ≤ m) : xParam m ≤ 1/15 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)

theorem fee_range (hm : 15 ≤ m) (hr : 3 ≤ r) :
    0 ≤ fee m r ∧ fee m r ≤ 1/10 := by
  have t := denom hr
  have a : 0 < 1-1/(r:ℝ) := by linarith only [t]
  have z := lower_cap hm hr
  have l := lower_pos (by omega : 2 ≤ m) (by omega : 2 ≤ r)
  have x := (x_pos (by omega : 2 ≤ m)).le
  have b : 0 ≤ 1/(r:ℝ)*lowerFail m r := by positivity
  have g : 0 ≤ 1-1/(r:ℝ)*lowerFail m r :=
    sub_nonneg.mpr ((mul_le_of_le_one_left l.le (by linarith only [a])).trans (by linarith only [z]))
  have q : (1-1/(r:ℝ)*lowerFail m r)/(1-1/(r:ℝ)) ≤ 3/2 :=
    (div_le_iff₀ a).mpr (by linarith only [t,b])
  exact ⟨mul_nonneg x (div_nonneg g a.le),
    (mul_le_mul (inv15 hm) q (div_nonneg g a.le) (by norm_num)).trans (by norm_num)⟩

theorem adj_cap (hm : 15 ≤ m) (hr : 3 ≤ r) :
    adj m r ≤ 107/100 ∧ adj m r ≤ keep m r + fee m r*50/27 := by
  have p := lower_drop (show 2 ≤ m by omega) (show 2 ≤ r by omega)
  have a := lower_cap hm hr
  have e : 54/100 ≤ 1-lowerFail (m+1) r := by linarith only [p,a]
  have pe : 0 < 1-lowerFail (m+1) r := by linarith only [e]
  have t := adj_eq (show 2 ≤ m by omega) (show 2 ≤ r by omega)
  rw [eOff] at t
  constructor
  · apply le_of_mul_le_mul_right _ pe
    have d := mul_le_mul (inv15 hm) a (lower_pos (by omega) (by omega)).le (by norm_num)
    linarith only [t,p,d,e]
  apply le_of_mul_le_mul_right _ pe
  linarith only [adj_diff (show 2 ≤ m by omega) hr,mul_le_mul_of_nonneg_left e (fee_range hm hr).1]

theorem Frame.large (p : Frame m r M T) (hm : 15 ≤ m) : 16*(r-1) ≤ T.card := by
  rw [p.pop]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Frame.fee_eq (p : Frame m r M T) :
    fee m r = rate T.card r * ((1-xParam m/((r:ℝ)-1))*(1-lowerFail m r/r)) := by
  have h := p.hm
  have t := p.hr
  have q := p.room
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have v : 0 < ((T.card-r:ℕ):ℝ) := by exact_mod_cast (show 0 < T.card-r by omega)
  have e := p.after_real
  have d : 0 < (m:ℝ)*(r-1)-1 := by linarith only [v,e]
  rw [fee,xParam,rate,show ((T.card-r:ℕ):ℝ) = (m:ℝ)*(r-1)-1 by linarith only [e]]
  field_simp

theorem Frame.fee_lower (p : Frame m r M T) (hm : 15 ≤ m) :
    rate T.card r*((1-1/(15*((r:ℝ)-1)))*(1-23/(50*(r:ℝ)))) ≤ fee m r := by
  have t := p.hr
  have rp : (3:ℝ) ≤ r := by exact_mod_cast t
  have g : 0 < (r:ℝ)-1 := by linarith
  have u := sub_le_sub_left (div_le_div_of_nonneg_right (inv15 hm) g.le) 1
  have a := sub_le_sub_left (div_le_div_of_nonneg_right (lower_cap hm t)
    (Nat.cast_nonneg (α := ℝ) r)) 1
  rw [div_div] at u a
  rw [p.fee_eq]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ ?_) (by unfold rate; positivity)
  · exact u
  · exact a
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  exact sub_nonneg.mpr ((div_le_iff₀ g).mpr (by linarith only [rp,inv15 hm]))

end Erdos1020.Slice.Traces
end
end FileTraceFee

/- Erdos1020General/TraceMass.lean -/
section FileTraceMass
/-! Exterior gain and total marked loss at the original score. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

def gain (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  blend r G H (1-lowerFail (m+1) r) (lowerFail (m+1) r)

def mass (m r : ℕ) (G : Family n) (H : Row n → ℝ) (T : Row n) :=
  avg (layer r T) (gain m r G H)

def charge (k r p : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  Score k r (loss r p M (ind G) X) (loss (r-1) p M H X)

def deficit (m r p : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  charge m r p M G H X / lowWeight m r

theorem gain_mean (ht : r ≤ T.card) (m : ℕ) (G : Family n) (H : Row n → ℝ) :
    mass m r G H T = (1-lowerFail (m+1) r)*avg (layer r T) (ind G) +
      lowerFail (m+1) r*avg (layer (r-1) T) H := by
  unfold mass gain blend nested
  rw [avg_add,avg_mul_left,avg_mul_left,avg_inc_marginal ht (Nat.sub_le r 1)]

theorem in_space (h : X ∈ layer r T) : X ∈ space r (Fin n) :=
  mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩

theorem Frame.gain_range (p : Frame m r M T) (o : Pair (m+1) r G H)
    (hx : X ∈ layer r T) :
    0 ≤ gain m r G H X ∧ gain m r G H X ≤ ind G X := by
  have r0 := p.hr
  have m0 := p.hm
  have a := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have b := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have h := o.lift (by omega) (in_space hx)
  unfold gain blend
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr b.le) (ind_range G X).1)
    (mul_nonneg a.le h.1),by linarith only [mul_le_mul_of_nonneg_left h.2 a.le]⟩

theorem Frame.mass_pos (p : Frame m r M T) (o : Pair (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) : 0 < mass m r G H T := by
  obtain ⟨X,hx,sub⟩ := hit
  have a : X ∈ layer r T := mem_powersetCard.mpr ⟨sub,o.uniform _ hx⟩
  have r0 := p.hr
  have m0 := p.hm
  have b := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have z := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  refine div_pos (sum_pos' (fun Y hy => (p.gain_range o hy).1) ⟨X,a,?_⟩)
    (by exact_mod_cast card_pos.mpr (show (layer r T).Nonempty from ⟨X,a⟩))
  unfold gain blend
  simp only [ind,hx,↓reduceIte,mul_one]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr b) (mul_nonneg z.le (o.lift (by omega) (in_space a)).1)

theorem Frame.balance (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    charge (m+1) r T.card M G H T = lowWeight (m+1) r*mass m r G H T := by
  have a := p.room
  have hm := p.hm
  have hr := p.hr
  have b := o.balance
  unfold Score mean space at b
  rw [charge,Score,loss_eq p.order.disjoint (by omega : r ≤ T.card),
    loss_eq p.order.disjoint (by omega : r-1 ≤ T.card),p.old.1,p.old.2,p.all,
    gain_mean (by omega : r ≤ T.card)]
  have t := weight_identity (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  linarith only [t,congrArg (· * avg (layer r T) (ind G)) t,b]

theorem Frame.mean_deficit (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (q : ℕ) :
    avg (layer r T) (deficit m r q M G H) = deficit m r q M G H T := by
  have h := p.room
  unfold deficit charge Score loss
  simp only [div_eq_mul_inv,avg_mul_right,avg_add,avg_mul_left]
  rw [hits_marginal le_rfl (by omega : r ≤ T.card),
    hits_marginal (Nat.sub_le r 1) (by omega : r ≤ T.card)]

end Erdos1020.Slice.Traces
end
end FileTraceMass

/- Erdos1020General/TraceRatio.lean -/
section FileTraceRatio
/-! The off-row price for the upper layer is at most that of the lower
layer. This preserves the cancellation in the local test. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r p : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def price (m r : ℕ) := upWeight m r / lowWeight m r

theorem price_pos (hm : 2 ≤ m) (hr : 2 ≤ r) : 0 < price m r :=
  div_pos (up_pos hm hr) (low_pos hm hr)

theorem normalized (hm : 2 ≤ m) (hr : 2 ≤ r) :
    deficit m r p M G H T = price m r*loss r p M (ind G) T + loss (r-1) p M H T := by
  rw [deficit,charge,Score,add_div,mul_div_cancel_left₀ _ (low_pos hm hr).ne',
    price,div_mul_eq_mul_div]

theorem price_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    price m r * failure m r = 1-lowerFail m r := by
  rw [price,div_mul_eq_mul_div,weight_identity hm hr,mul_div_cancel_left₀ _ (low_pos hm hr).ne']

theorem compare_cost (hm : 2 ≤ m) (hr : 3 ≤ r) :
    price m r * (1-dOff m r) ≤ adj m r*price (m+1) r*(1-failure (m+1) r) := by
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have k : 2 ≤ m+1 := by omega
  have ef := lower_drop b s
  have ff := lower_lt b s
  have e := lower_pos k s
  have t := (x_pos b).le
  have z : 0 ≤ 1-eOff m r := by
    unfold eOff
    exact sub_nonneg.mpr ((mul_le_of_le_one_left (lower_pos b s).le
      (sub_le_self _ t)).trans ff.le)
  have f : lowerFail (m+1) r*(1-lowerFail m r)*(1-dOff m r) ≤
      lowerFail m r*(1-eOff m r)*(1-failure (m+1) r) := by
    have q := mul_nonneg (sub_nonneg.mpr ef) z
    unfold dOff eOff at *
    rw [fail_eq k s]
    linarith only [q,mul_nonneg (mul_nonneg (mul_nonneg e.le t)
      (show 0 ≤ 1/(r:ℝ) by positivity)) (sq_nonneg (lowerFail m r))]
  have e1 := price_eq b s
  have e2 := price_eq k s
  have t1 := adj_eq b s
  apply le_of_mul_le_mul_right _ (mul_pos (failure_pos b s) (failure_pos k s))
  calc
    _ = (1-lowerFail m r)*(1-dOff m r)*failure (m+1) r := by
      rw [← e1]; ring
    _ ≤ (1-eOff m r)*(1-failure (m+1) r)*failure m r := by
      rw [fail_eq k s,fail_eq b s] at *
      linarith only [mul_le_mul_of_nonneg_left f
        (show 0 ≤ 1-1/(r:ℝ) by linarith only [denom hr])]
    _ = _ := by rw [← t1,← e2]; ring

theorem Frame.deficit_bound (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    deficit m r (T.card-r) M G H T ≤ adj m r * mass m r G H T := by
  have hr := p.hr
  have hm := p.hm
  have h := p.room
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have k : 2 ≤ m+1 := by omega
  have g : loss r (T.card-r) M (ind G) T * (1-avoid r M.card T.card) ≤
      loss r T.card M (ind G) T * (1-avoid r M.card (T.card-r)) :=
    shift_loss p.order (decreasing_ind o.shifted) (by omega) (by omega)
  have l : loss (r-1) (T.card-r) M H T * (1-avoid (r-1) M.card T.card) ≤
      loss (r-1) T.card M H T * (1-avoid (r-1) M.card (T.card-r)) :=
    shift_loss p.order o.dec (by omega) (by omega)
  rw [p.old.1,p.fresh.1,← dOff] at g
  rw [p.old.2,p.fresh.2,← eOff,← adj_eq b s] at l
  have e : deficit (m+1) r T.card M G H T = mass m r G H T := by
    rw [deficit,p.balance o,mul_div_cancel_left₀ _ (low_pos k s).ne']
  rw [← e,normalized b s,normalized k s,mul_add]
  apply add_le_add
  · have a : 0 < 1-failure (m+1) r := by
      have u := lower_lt k s
      have f := lower_pos k s
      rw [fail_eq k s]
      exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left f.le
        (sub_le_self _ (by positivity))) u)
    apply le_of_mul_le_mul_right _ a
    linarith only [mul_le_mul_of_nonneg_left g (price_pos b s).le,
      mul_le_mul_of_nonneg_right (compare_cost hm hr) (loss_nn (ind_range G) M T r T.card)]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (lower_lt k s))
  linarith only [l]

end Erdos1020.Slice.Traces
end
end FileTraceRatio

/- Erdos1020General/TraceLocal.lean -/
section FileTraceLocal
/-! Local comparison off a genuine exterior upper row. Both tests take
place on the same exterior r-slice. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

theorem Frame.deficit_range (p : Frame m r M T) (o : Pair (m+1) r G H) (hm : 15 ≤ m)
    (X : Row n) : 0 ≤ deficit m r (T.card-r) M G H X ∧
      deficit m r (T.card-r) M G H X ≤ 21/10 := by
  have hr := p.hr
  have h := p.room
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have u := up_nonneg b s
  have v := low_pos b s
  have l := loss_cap (ind_range G) p.order.disjoint
    (by omega : r ≤ T.card-r) (by omega) X
  have t := loss_cap o.range p.order.disjoint
    (by omega : r-1 ≤ T.card-r) (by omega) X
  rw [p.fresh.1,← dOff] at l
  rw [p.fresh.2,← eOff] at t
  unfold deficit charge Score
  refine ⟨div_nonneg (add_nonneg
    (mul_nonneg u (loss_nn (ind_range G) _ _ _ _))
    (mul_nonneg v.le (loss_nn o.range _ _ _ _))) v.le,(div_le_iff₀ v).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left l u,mul_le_mul_of_nonneg_left t v.le,
    weight_sum m r,budget_eq b hr,Weights.third b s,
    mul_le_mul_of_nonneg_left (fee_range hm hr).2 v.le]

theorem K_gain (h : r ≤ (T \ X).card) (m : ℕ) (G : Family n) (H : Row n → ℝ) :
    K r T (gain m r G H) X =
      (1-lowerFail (m+1) r)*K r T (ind G) X + lowerFail (m+1) r*K (r-1) T H X := by
  unfold K
  exact gain_mean h m G H

theorem K_deficit (m r q : ℕ) (M T X : Row n) (G : Family n) (H : Row n → ℝ) :
    K r T (deficit m r q M G H) X =
      Score m r (K r T (loss r q M (ind G)) X) (K r T (loss (r-1) q M H) X) /
        lowWeight m r := by
  unfold K deficit charge Score
  simp only [div_eq_mul_inv,avg_mul_right,avg_add,avg_mul_left]

theorem Frame.local_test (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement m r) (hx : X ∈ layer r T) (pos : 0 < gain m r G H X) :
    fee m r + keep m r*K r T (gain m r G H) X ≤
      K r T (deficit m r (T.card-r) M G H) X := by
  have hr := p.hr
  have hm := p.hm
  have h := p.room
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have v := low_pos b s
  have selected : X ∈ G := by
    have e := pos.trans_le (p.gain_range o hx).2
    by_contra miss
    simp [ind,miss] at e
  have score := (o.off_upper b s p.ground ls selected).1
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have size : r ≤ (T \ X).card := by rw [card_sdiff_of_subset sub,sz]; omega
  have size' : r ≤ Xᶜ.card := by
    rw [card_compl,Fintype.card_fin,sz]
    have room := (off_size b s p.ground).2.2
    omega
  rw [K_test size',Score] at score
  have u := (avg_range (S := layer (r-1) (T \ X)) (fun Y _ => o.range Y)).1
  change 0 ≤ K (r-1) T H X at u
  have cost := mul_le_mul_of_nonneg_right (keep_range hm hr).2.2 u
  rw [K_deficit,le_div_iff₀ v,Score,K_gain size,
    off_loss p.order.disjoint hx le_rfl h,
    off_loss p.order.disjoint hx (Nat.sub_le r 1) h,p.all,p.fresh.1,p.fresh.2,
    ← dOff,← eOff]
  linarith only [score,weight_sum m r,budget_eq b hr,
    mul_le_mul_of_nonneg_left cost v.le,congrArg (· * K r T (ind G) X) (keep_eq b hr)]

end Erdos1020.Slice.Traces
end
end FileTraceLocal

/- Erdos1020General/TraceMap.lean -/
section FileTraceMap
/-! Relabel an arbitrary exterior population by an initial interval.
The link, the nested averaging operator and the disjoint averaging
operator all commute with the relabelling. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q r : ℕ} {T : Row n} {e : Fin q ↪ Fin n}

def pull (e : Fin q ↪ Fin n) (f : Row n → ℝ) (X : Row q) := f (X.map e)

def link (r : ℕ) (f : Row n → ℝ) (T : Row n) (i : Fin n) :=
  avg (layer (r-1) (T.erase i)) (fun A => f (insert i A))

theorem image_mem (im : univ.map e = T) (i : Fin q) : e i ∈ T := by
  rw [← im]
  exact mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem image_row (im : univ.map e = T) {X : Row q} (h : X ∈ space r (Fin q)) :
    X.map e ∈ layer r T := by
  rw [← im,layer,mem_powersetCard,map_subset_map,card_map]
  exact mem_powersetCard.mp h

theorem mean_pull (im : univ.map e = T) (r : ℕ) (f : Row n → ℝ) :
    mean r (pull e f) = avg (layer r T) f := by
  rw [← im,K5M2.avg_layer_map]
  rfl

theorem nested_pull (e : Fin q ↪ Fin n) (r : ℕ) (f : Row n → ℝ) :
    pull e (nested r f) = nested r (pull e f) := by
  ext X
  exact K5M2.avg_layer_map X e r f

theorem K_pull (im : univ.map e = T) (r : ℕ) (f : Row n → ℝ) (X : Row q) :
    K r univ (pull e f) X = K r T f (X.map e) := by
  rw [← im,K,K,← Finset.map_sdiff,K5M2.avg_layer_map]
  rfl

theorem link_pull (im : univ.map e = T) (r : ℕ) (f : Row n → ℝ) (i : Fin q) :
    link r (pull e f) univ i = link r f T (e i) := by
  rw [← im,link,link,← map_erase,K5M2.avg_layer_map]
  simp only [pull,map_insert]

theorem condition {i : Fin n} (hi : i ∈ T) (hr : 1 ≤ r) (f : Row n → ℝ) :
    avg (layer r T) f = ((r:ℝ)/T.card)*link r f T i +
      (1-(r:ℝ)/T.card)*avg (layer r (T.erase i)) f := by
  have a := avg_insert (T.erase i) i (notMem_erase i T) r hr f
  have g : ((T.erase i).card:ℝ)+1 = T.card := by
    exact_mod_cast card_erase_add_one hi
  rw [insert_erase hi,g] at a
  exact a

theorem siteMean_link (hr : 1 ≤ r) (f : Row n → ℝ) (i : Fin n) :
    siteMean r f i = link r f univ i := by
  have nz : 0 < n := i.pos
  have pos : 0 < (r:ℝ)/n := by positivity
  have t := condition (mem_univ i) hr (fun X => f X * atLabel i X)
  have empty : avg (layer r (univ.erase i)) (fun X => f X * atLabel i X) = 0 := by
    rw [avg,sum_eq_zero,zero_div]
    intro X hx
    have miss : i ∉ X := fun h => notMem_erase i univ ((mem_powersetCard.mp hx).1 h)
    simp [atLabel,miss]
  rw [empty,mul_zero,add_zero,card_univ,Fintype.card_fin] at t
  rw [siteMean,site,ip,EMC.Spec.dot,space,t,mul_div_cancel_left₀ _ pos.ne']
  simp [link,atLabel]

end Erdos1020.Slice.Traces
end
end FileTraceMap

/- Erdos1020General/TraceModel.lean -/
section FileTraceModel
/-! The two exterior functions satisfy the fourth moment model as soon
as one has the point link inequality. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def Links (m r : ℕ) (G : Family n) (H : Row n → ℝ) (T : Row n) :=
  ∀ i ∈ T, link r (gain m r G H) T i ≤ 7/3*mass m r G H T

theorem Frame.model (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) (ls : LSStatement m r) (hm : 15 ≤ m)
    (h : Links m r G H T) {e : Fin T.card ↪ Fin n} (im : univ.map e = T) :
    Exterior.Model r (pull e (gain m r G H)) (pull e (deficit m r (T.card-r) M G H))
      (fee m r) (keep m r) := by
  have hr := p.hr
  have z := p.mass_pos o.toPair hit
  have u := keep_range p.hm hr
  have a := adj_cap hm hr
  refine ⟨⟨?_,?_,?_⟩,p.large hm,⟨u.1,u.2.1⟩,?_,?_,?_,?_,p.fee_lower hm⟩
  · intro X hx
    have r0 := p.gain_range o.toPair (image_row im hx)
    exact ⟨r0.1,r0.2.trans (ind_range G _).2⟩
  · intro X _
    exact p.deficit_range o.toPair hm _
  · rw [mean_pull im,mean_pull im,p.mean_deficit]
    exact (p.deficit_bound o).trans (mul_le_mul_of_nonneg_right a.1 z.le)
  · rw [mean_pull im]
    exact z
  · intro i
    rw [siteMean_link (by omega),link_pull im,mean_pull im]
    exact h _ (image_mem im i)
  · intro X hx pos
    rw [K_pull im,K_pull im]
    exact p.local_test o.toPair ls (image_row im hx) pos
  rw [mean_pull im,mean_pull im,p.mean_deficit]
  exact (p.deficit_bound o).trans (mul_le_mul_of_nonneg_right a.2 z.le)

theorem Frame.gap (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) (ls : LSStatement m r) (hm : 15 ≤ m)
    (h : Links m r G H T) :
    1/25 < mass m r G H T ∧ (5 ≤ r → 1/20 < mass m r G H T) := by
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map e = T := map_orderEmbOfFin_univ _ _
  have g := p.model o hit ls hm h im
  rw [mass,← mean_pull im]
  exact ⟨g.floor p.hr,g.strong⟩

theorem Frame.lower_mean (p : Frame m r M T) (o : Pair (m+1) r G H) :
    avg (layer (r-1) T) H ≤ avg (layer r T) (ind G) := by
  have h := p.room
  have hr := p.hr
  rw [← avg_inc_marginal (show r ≤ T.card by omega) (Nat.sub_le r 1)]
  exact avg_mono fun X hx => (o.lift (by omega) (in_space hx)).2

theorem Frame.compare (p : Frame m r M T) (o : Pair (m+1) r G H) (hm : 4 ≤ m) :
    17/20*mass m r G H T ≤
      Score m (r-1) (avg (layer r T) (ind G)) (avg (layer (r-1) T) H) := by
  have hr := p.hr
  have t := p.room
  have a := lower_third (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have b := Weights.upper hm (by omega : 2 ≤ r-1)
  have u := p.lower_mean o
  have g : 17/20*(1-lowerFail (m+1) r) ≤ 1-lowWeight m (r-1) := by linarith only [a,b]
  rw [gain_mean (by omega),Score,upWeight]
  linarith only [mul_le_mul_of_nonneg_right g (sub_nonneg.mpr u),
    (avg_range (S := layer (r-1) T) fun X _ => o.range X).1]

theorem large_window (hm : 15 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (o : Obstruction (m+1) r G H) (ls : LSStatement m r)
    (h : Links m r G H (ext n (m+1))) :
    3/100 < exteriorAverage (m+1) r G H ∧
      1/(2*((m:ℝ)+1)) < exteriorAverage (m+1) r G H := by
  have p := initial (by omega) hr pop
  obtain ⟨X,hx,off⟩ := o.exterior
  have hit : ∃ Y ∈ G, Y ⊆ ext n (m+1) :=
    ⟨X,hx,fun i hi => mem_filter.mpr ⟨mem_univ _,off i hi⟩⟩
  have a := (p.gap o.toOnLine hit ls hm h).1
  have b := p.compare o.toPair (by omega)
  have u : 1/(2*((m:ℝ)+1)) ≤ 1/32 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [show (15:ℝ) ≤ m by exact_mod_cast hm])
  unfold exteriorAverage
  rw [Nat.add_sub_cancel]
  constructor <;> linarith only [a,b,u]

end Erdos1020.Slice.Traces
end
end FileTraceModel

/- Erdos1020General/TraceSingleton.lean -/
section FileTraceSingleton
/-! Charge failure of a singleton to the exterior mass, even after
conditioning on the omission of a particular exterior point. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r s : ℕ} {M T : Row n} {G : Family n} {H f : Row n → ℝ} {i : Fin n}

def single (s : ℕ) (M : Row n) (f : Row n → ℝ) :=
  block s 1 M (fun X => 1-f X)

theorem Frame.singletons (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    price (m+1) r*lowerFail (m+1) r*single r M (ind G) T +
      retention m r*lowerFail (m+1) r*single (r-1) M H T ≤ mass m r G H T := by
  have a := p.hm
  have t := p.hr
  have g : 1 ≤ M.card := by rw [p.size]; omega
  have v : 2 ≤ m+1 := by omega
  have b : 2 ≤ r := by omega
  have l := singleton_cost (ind_range G) g (by omega : 1 ≤ r) T
  have u := singleton_cost o.range g (by omega : 1 ≤ r-1) T
  rw [p.singles.1] at l
  rw [p.singles.2] at u
  have z : deficit (m+1) r T.card M G H T = mass m r G H T := by
    rw [deficit,p.balance o,mul_div_cancel_left₀ _ (low_pos v b).ne']
  rw [normalized v b] at z
  rw [mul_assoc,← z]
  exact add_le_add (mul_le_mul_of_nonneg_left l (price_pos v b).le) u

theorem single_omit (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hi : i ∈ T)
    (hs : 2 ≤ s) (M : Row n) :
    (1-((s-1:ℕ):ℝ)/T.card)*single s M f (T.erase i) ≤ single s M f T := by
  unfold single block
  rw [← avg_mul_left]
  refine avg_mono fun J _ => ?_
  dsimp only
  rw [condition hi (by omega : 1 ≤ s-1) (fun Y => 1-f (J ∪ Y))]
  refine le_add_of_nonneg_left (mul_nonneg (by positivity) ?_)
  exact (avg_range fun Y _ => ⟨sub_nonneg.mpr (h _).2,sub_le_self _ (h _).1⟩).1

theorem Frame.omission (p : Frame m r M T) :
    (1+xParam m)*(1-((r-1:ℕ):ℝ)/T.card) = 1 ∧
    (1+xParam m)*retention m r*(1-((r-1-1:ℕ):ℝ)/T.card) = 1 := by
  have h := p.hm
  have t := p.hr
  have mp : 0 < (m:ℝ) := by positivity
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [xParam,retention,p.pop,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (show 1 ≤ r-1 by omega),Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  constructor <;> field_simp <;> ring

theorem Frame.omit_price (p : Frame m r M T) (o : OnLine (m+1) r G H) (hi : i ∈ T) :
    price (m+1) r*lowerFail (m+1) r*single r M (ind G) (T.erase i) +
      lowerFail (m+1) r*single (r-1) M H (T.erase i) ≤ (1+xParam m)*mass m r G H T := by
  have hm := p.hm
  have hr := p.hr
  have a := single_omit (ind_range G) hi (by omega : 2 ≤ r) M
  have b := single_omit o.range hi (by omega : 2 ≤ r-1) M
  have x := x_pos (by omega : 2 ≤ m)
  have z := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have c := price_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have u : 0 ≤ retention m r := by unfold retention; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.singletons o) (by positivity))
  rw [mul_add]
  apply add_le_add
  · have l := mul_le_mul_of_nonneg_left a
      (show 0 ≤ (1+xParam m)*(price (m+1) r*lowerFail (m+1) r) by positivity)
    linarith only [l,congrArg (· * (price (m+1) r*lowerFail (m+1) r*single r M (ind G)
      (T.erase i))) p.omission.1]
  have l := mul_le_mul_of_nonneg_left b
    (show 0 ≤ (1+xParam m)*(retention m r*lowerFail (m+1) r) by positivity)
  linarith only [l,congrArg (· * (lowerFail (m+1) r*single (r-1) M H (T.erase i))) p.omission.2]

end Erdos1020.Slice.Traces
end
end FileTraceSingleton

/- Erdos1020General/TraceCondition.lean -/
section FileTraceCondition
/-! Conditional gain at a fixed exterior point. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {i : Fin n}

def dropRate (m r : ℕ) := (1+xParam m)/r

theorem siteMean_nested (hr : 2 ≤ r) (hn : r ≤ n) (H : Row n → ℝ) (i : Fin n) :
    let a := (n:ℝ)/(r*extensions n r)
    siteMean r (nested (r-1) H) i =
      (1-a)*siteMean (r-1) H i + a*mean (r-1) H := by
  have v := extensions_pos hn
  have h : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have g : 0 < n := by omega
  dsimp only [siteMean]
  rw [site_lift (by omega) hn,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  field_simp
  unfold extensions
  ring

theorem Frame.drop_rate (p : Frame m r M T) :
    (T.card:ℝ)/(r*extensions T.card r) = dropRate m r := by
  have hm := p.hm
  have hr := p.hr
  have u := p.room
  have e := p.after_real
  rw [Nat.cast_sub (by omega : r ≤ T.card)] at e
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [extensions,e,p.pop,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,dropRate,xParam]
  field_simp

theorem Frame.link_nested (p : Frame m r M T) (hi : i ∈ T) (H : Row n → ℝ) :
    link r (nested (r-1) H) T i =
      (1-dropRate m r)*link (r-1) H T i + dropRate m r*avg (layer (r-1) T) H := by
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map e = T := map_orderEmbOfFin_univ _ _
  obtain ⟨j,_,rfl⟩ := mem_map.mp (show i ∈ univ.map e from im.symm ▸ hi)
  have hr := p.hr
  have g := p.room
  have a := siteMean_nested (by omega : 2 ≤ r) (by omega : r ≤ T.card) (pull e H) j
  dsimp only at a
  rw [siteMean_link (by omega),siteMean_link (by omega),← nested_pull,
    link_pull im,link_pull im,mean_pull im,p.drop_rate] at a
  exact a

theorem Frame.link_gain (p : Frame m r M T) (hi : i ∈ T) (G : Family n) (H : Row n → ℝ) :
    link r (gain m r G H) T i =
      (1-lowerFail (m+1) r)*link r (ind G) T i +
      lowerFail (m+1) r*((1-dropRate m r)*link (r-1) H T i +
        dropRate m r*avg (layer (r-1) T) H) := by
  rw [← p.link_nested hi H]
  unfold gain blend link
  rw [avg_add,avg_mul_left,avg_mul_left]

theorem Frame.mass_floor (p : Frame m r M T) (o : Pair (m+1) r G H) :
    avg (layer (r-1) T) H ≤ mass m r G H T := by
  have a := p.hm
  have b := p.hr
  have u := p.room
  have e := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [gain_mean (by omega)]
  linarith only [mul_le_mul_of_nonneg_left (p.lower_mean o) (sub_nonneg.mpr e.le)]

theorem Frame.relax_link (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ T) :
    link r (gain m r G H) T i ≤
      (1-lowerFail (m+1) r)*link r (ind G) T i +
      lowerFail (m+1) r*link (r-1) H T i +
      lowerFail (m+1) r*dropRate m r*mass m r G H T := by
  have a := p.hm
  have b := p.hr
  have e := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have x := x_pos (by omega : 2 ≤ m)
  have g : 0 ≤ link (r-1) H T i := (avg_range fun Y _ => o.range _).1
  have z : 0 ≤ lowerFail (m+1) r*dropRate m r := by unfold dropRate; positivity
  rw [p.link_gain hi]
  linarith only [mul_le_mul_of_nonneg_left (p.mass_floor o) z,mul_nonneg z g]

end Erdos1020.Slice.Traces
end
end FileTraceCondition

/- Erdos1020General/TraceLink.lean -/
section FileTraceLink
/-! The link estimate required for the fourth moment. The only remaining
combinatorial input here is the inequality for the selector on m+1 roles. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {i : Fin n}

def penalty (k t : ℕ) := (1-failure k t)/failure k t

def SelectedLinks (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  ∀ i ∈ T, (1-lowerFail (m+1) (r-1))*link r (ind G) T i +
    lowerFail (m+1) (r-1)*link (r-1) H T i ≤
    (1-lowerFail (m+1) (r-1))*(penalty (m+1) (r-1)*single r M (ind G) (T.erase i) +
      single (r-1) M H (T.erase i))

theorem penalty_cap (hm : 1 ≤ m) (hr : 3 ≤ r) :
    penalty (m+1) (r-1)*(1-1/(r:ℝ)) ≤ 2 := by
  have inv := Weights.inv_D_upper hm (by omega : 2 ≤ r-1)
  have f := failure_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r-1)
  have a : (3:ℝ) ≤ r := by exact_mod_cast hr
  have b : 0 < (r:ℝ)-1-1 := by linarith
  have u : 0 < (r:ℝ)-1 := by linarith
  rw [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one] at inv
  have t : 1/((r:ℝ)-1-1) ≤ 2/((r:ℝ)-1) :=
    (div_le_div_iff₀ b u).mpr (by linarith)
  have c : penalty (m+1) (r-1) ≤ 2+2/((r:ℝ)-1) := by
    rw [penalty,sub_div,div_self f.ne']
    linarith only [inv,t]
  refine (mul_le_mul_of_nonneg_right c (le_trans (by norm_num) (denom hr))).trans_eq ?_
  field_simp
  ring

theorem penalty_price (hm : 1 ≤ m) (hr : 3 ≤ r) :
    (1-lowerFail (m+1) r)*penalty (m+1) (r-1) ≤ 2*(price (m+1) r*lowerFail (m+1) r) := by
  have b : 2 ≤ m+1 := by omega
  have t : 2 ≤ r := by omega
  have s := mul_le_mul_of_nonneg_right (penalty_cap hm hr)
    (mul_nonneg (price_pos b t).le (lower_pos b t).le)
  rw [← price_eq b t,fail_eq b t]
  linarith only [s]

theorem reweight {a b u v w : ℝ} (lt : b < 1) (le : a ≤ b) (p : 0 ≤ v)
    (h : (1-b)*u+b*v ≤ (1-b)*w) : (1-a)*u+a*v ≤ (1-a)*w := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (le.trans lt.le)),
    mul_le_mul_of_nonneg_right le p]

theorem Frame.site_cap (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (sel : SelectedLinks m r M T G H) (hi : i ∈ T) :
    (1-lowerFail (m+1) r)*link r (ind G) T i +
      lowerFail (m+1) r*link (r-1) H T i ≤ 2*(1+xParam m)*mass m r G H T := by
  have hm := p.hm
  have hr := p.hr
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have pos : 0 ≤ link (r-1) H T i := (avg_range fun Y _ => o.range _).1
  have s := reweight (lower_lt k t) (lower_mono k t (Nat.sub_le r 1)) pos (sel _ hi)
  have b := lower_third k (by omega : 2 ≤ r)
  have h : 1-lowerFail (m+1) r ≤ 2*lowerFail (m+1) r := by linarith only [b]
  have z : 0 ≤ single r M (ind G) (T.erase i) := (block_range (ind_range _) _ _ _ _).1
  have v : 0 ≤ single (r-1) M H (T.erase i) := (block_range o.range _ _ _ _).1
  exact s.trans (by linarith only [p.omit_price o hi,mul_le_mul_of_nonneg_right h v,
    mul_le_mul_of_nonneg_right (penalty_price (by omega : 1 ≤ m) hr) z])

theorem Frame.links (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (hm : 15 ≤ m) (sel : SelectedLinks m r M T G H) : Links m r G H T := by
  intro i hi
  have hr := p.hr
  have x := x_pos (by omega : 2 ≤ m)
  have a := lower_cap (show 15 ≤ m+1 by omega) hr
  have b : dropRate m r ≤ 16/45 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [inv15 hm,show (3:ℝ) ≤ r by exact_mod_cast hr])
  have u := mul_le_mul a b (by unfold dropRate; positivity) (by norm_num)
  have v : 2*(1+xParam m)+lowerFail (m+1) r*dropRate m r ≤ 7/3 := by
    linarith only [inv15 hm,u]
  have w := (avg_range (S := layer (r-1) T) fun X _ => o.range X).1.trans (p.mass_floor o.toPair)
  linarith only [p.site_cap o sel hi,p.relax_link o.toPair hi,mul_le_mul_of_nonneg_right v w]

end Erdos1020.Slice.Traces
end
end FileTraceLink

/- Erdos1020General/LastShift.lean -/
section FileLastShift
/-! Ordinary shifts retain both layers when insertion at a distinguished
last label holds. This is the form needed after selecting the roles. -/

namespace Erdos1020
open Finset
open scoped FinsetFamily

namespace LastShift
variable {n k r : ℕ} {F : Family n} {i j z a : Fin n} {X : Finset (Fin n)}

/-- Every accepted row containing z may exchange it for any unused point. -/
def Insertion (F : Family n) (z : Fin n) : Prop :=
  ∀ X ∈ F, z ∈ X → ∀ a, a ∉ X → insert a (X.erase z) ∈ F

def deletion (F : Family n) (z : Fin n) : Family n :=
  F.filter fun X => z ∉ X

def Statement (q k r : ℕ) : Prop :=
  ∀ F : Family (q+1), (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
    Insertion F (Fin.last q) → ∃ G : Family (q+1),
      IsLeftShifted G ∧ (∀ X ∈ G, X.card = r) ∧ ¬ G.HasHypergraphMatching k ∧
        ∀ t, (Twin.part G t).card = (Twin.part F t).card

private lemma replacement (hi : i ∉ X) (hj : j ∈ X) :
    UV.compress {i} {j} X = insert i (X.erase j) := by
  rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr hi) (singleton_subset_iff.mpr hj)]
  ext v
  have ne : i ≠ j := by rintro rfl; contradiction
  by_cases e : v = i
  · subst v; simp [ne]
  simp [e,and_comm]

private lemma outside (zi : z ≠ i) (zj : z ≠ j) :
    z ∈ UV.compress {i} {j} X ↔ z ∈ X := by
  unfold UV.compress
  split <;> simp [zi,zj]

private lemma stays (h : i ∈ X ∨ j ∉ X) :
    UV.compress {i} {j} X = X := by
  rw [UV.compress,ite_eq_right]
  exact fun v => h.elim (disjoint_singleton_left.mp v.1)
    (fun no => no (singleton_subset_iff.mp v.2))

private lemma commute (zi : z ≠ i) (zj : z ≠ j) (ai : a ≠ i) (aj : a ≠ j) :
    UV.compress {i} {j} (insert a (X.erase z)) =
       insert a ((UV.compress {i} {j} X).erase z) := by
  by_cases hi : i ∈ X
  · rw [stays (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨zi.symm,hi⟩))),stays (Or.inl hi)]
  by_cases hj : j ∈ X
  · rw [replacement (by simp [ai.symm,hi]) (mem_insert_of_mem (mem_erase.mpr ⟨zj.symm,hj⟩)),
      replacement hi hj,erase_insert_of_ne aj,erase_insert_of_ne zi.symm,
      erase_right_comm,insert_comm]
  rw [stays (Or.inr (by simp [aj.symm,hj])),stays (Or.inr hj)]

/-- The deletion commutes with compression at any two ordinary points. -/
theorem deletion_compress (F : Family n) (zi : z ≠ i) (zj : z ≠ j) :
    deletion (𝓒 {i} {j} F) z = 𝓒 {i} {j} (deletion F z) := by
  ext X
  simp only [deletion,mem_filter,UV.mem_compression,outside zi zj]
  constructor
  · rintro ⟨h,hz⟩
    rcases h with ⟨a,b⟩ | ⟨a,Y,b,e⟩
    · exact .inl ⟨⟨a,hz⟩,b,hz⟩
    · exact .inr ⟨fun h => a h.1,Y,⟨b,by rwa [← outside zi zj,e]⟩,e⟩
  rintro (⟨⟨a,hz⟩,b,_⟩ | ⟨a,Y,⟨b,hz⟩,e⟩)
  · exact ⟨.inl ⟨a,b⟩,hz⟩
  have off : z ∉ X := by rwa [← e,outside zi zj]
  exact ⟨.inr ⟨fun h => a ⟨h,off⟩,Y,b,e⟩,off⟩

/-- Proof by inspecting whether X moved and whether the replacement
point is among the two shifting labels. -/
theorem insertion_compress (zi : z ≠ i) (zj : z ≠ j) (p : Insertion F z) :
    Insertion (𝓒 {i} {j} F) z := by
  intro X hx hz a off
  rcases UV.mem_compression.mp hx with ⟨h,hc⟩ | ⟨out,Y,hy,rfl⟩
  · refine UV.mem_compression.mpr (.inl ⟨p X h hz a off,?_⟩)
    by_cases ai : a = i
    · subst a
      rw [stays (Or.inl (mem_insert_self _ _))]
      exact p X h hz i off
    by_cases aj : a = j
    · subst a
      by_cases ix : i ∈ X
      · rw [stays (Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨zi.symm,ix⟩)))]
        exact p X h hz j off
      have jx : j ∉ X.erase z := fun g => off (mem_of_mem_erase g)
      rw [replacement (by simp [Ne.symm ai,ix]) (mem_insert_self _ _),erase_insert jx]
      exact p X h hz i ix
    rw [commute zi zj ai aj]
    exact p _ hc ((outside zi zj).mpr hz) _ (by rwa [outside ai aj])
  · have moved : i ∉ Y ∧ j ∈ Y := by
      by_contra! h
      rw [stays (show i ∈ Y ∨ j ∉ Y by tauto)] at out
      exact out hy
    obtain ⟨iy,jy⟩ := moved
    have zy := (outside zi zj).mp hz
    have ai : a ≠ i := by
      rintro rfl
      rw [replacement iy jy] at off
      exact off (mem_insert_self _ _)
    by_cases aj : a = j
    · subst a
      rw [replacement iy jy,erase_insert_of_ne zi.symm,erase_right_comm,insert_comm,
          insert_erase (mem_erase.mpr ⟨zj.symm,jy⟩)]
      have mem := p Y hy zy i iy
      exact UV.mem_compression.mpr (.inl ⟨mem,by rwa [stays (Or.inl (mem_insert_self _ _))]⟩)
    rw [← commute zi zj ai aj]
    exact UV.compress_mem_compression (p _ hy zy a (by rwa [outside ai aj] at off))

open Twin in
theorem deletion_count {q : ℕ} (W : Family (q+1)) :
    (part W false).card = (deletion W (Fin.last q)).card := by
  refine card_bij (fun X _ => liftEdge false X) ?_ ?_ ?_
  · intro X h
    exact mem_filter.mpr ⟨mem_part.mp h,by simp [liftEdge]⟩
  · intro X _ Y _ eq
    exact map_injective Fin.castSuccEmb eq
  · intro X hx
    obtain ⟨inW,off⟩ := mem_filter.mp hx
    let Y := (univ : Finset (Fin q)).filter fun i => i.castSucc ∈ X
    have e : liftEdge false Y = X := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [liftEdge,off]
      | cast i => rw [old]; simp [Y]
    exact ⟨Y,mem_part.mpr (by rwa [e]),e⟩

theorem shift (q k r : ℕ) : Statement q k r := by
  intro F u free ins
  let z := Fin.last q
  let P (W : Family (q+1)) := Insertion W z ∧ (deletion W z).card = (deletion F z).card
  have stable : ∀ W, P W → ∀ i j : Fin (q+1), i < j → ∀ X ∈ W, j ∈ X → i ∉ X →
      insert i (X.erase j) ∉ W → P (𝓒 {i} {j} W) := by
    intro W h i j lt X hx hj hi out
    have zi : z ≠ i := (lt.trans_le (Fin.le_last j)).ne.symm
    have zj : z ≠ j := fun eq => out (eq ▸ h.1 X hx (eq.symm ▸ hj) i hi)
    refine ⟨insertion_compress zi zj h.1,?_⟩
    rw [deletion_compress W zi zj,UV.card_compression,h.2]
  obtain ⟨G,sz,v,safe,sh,_,num⟩ := Twin.shift_free_with P stable F u free ⟨ins,rfl⟩
  have eq : (Twin.part G false).card = (Twin.part F false).card := by
    rw [deletion_count,deletion_count]
    exact num
  refine ⟨G,sh,v,safe,?_⟩
  rintro (_|_)
  · exact eq
  rw [Twin.split_card G,Twin.split_card F] at sz
  omega


end LastShift
end Erdos1020
end FileLastShift

/- Erdos1020General/Selector.lean -/
section FileSelector
/-! A rank reduction by assigning one distinct deleted label to each row.
The selectors may be arbitrary intersecting families. In particular a
selector can be membership of a fixed label already in the ground set. -/

namespace Erdos1020.Selector
open Finset
variable {ι V : Type*}

/-- An unrestricted row may receive any role. Other rows need a witness
in the intersecting family of an allowed role. -/
def accepts (A B : ι → Finset V → Prop) (x : Finset V) : Prop :=
  (∀ i, A i x) ∨ ∃ i, B i x ∧ A i x

theorem assignment [Finite ι] (A B : ι → Finset V → Prop)
    (inter : ∀ i x y, B i x → B i y → ¬ Disjoint x y)
    (X : ι → Finset V) (free : Pairwise fun i j => Disjoint (X i) (X j))
    (ok : ∀ i, accepts A B (X i)) :
    ∃ σ : Equiv.Perm ι, ∀ i, A (σ i) (X i) := by
  classical
  let R := { i : ι // ¬ ∀ j, A j (X i) }
  have witness : ∀ i : R, ∃ j, B j (X i) ∧ A j (X i) :=
    fun i => (ok i).resolve_left i.property
  choose f hf using witness
  have inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    by_contra ne
    apply inter (f j) (X i) (X j) _ (hf j).1 (free ne)
    rw [← h]
    exact (hf i).1
  obtain ⟨σ, ext⟩ := Equiv.Perm.exists_extending_pair
    (fun i : R => i.val) f Subtype.val_injective inj
  refine ⟨σ, fun i => ?_⟩
  by_cases h : ∀ j, A j (X i)
  · exact h _
  · let t : R := ⟨i, h⟩
    change A (σ t.val) (X t.val)
    rw [ext t]
    exact (hf t).2

variable [DecidableEq V]

/-- Adding an ordinary point preserves acceptance if it preserves both
the role tests and the selector tests. -/
theorem insertion (G H B : ι → Finset V → Prop) (x : Finset V) (v : V)
    (allows : ∀ i, H i x → G i (insert v x))
    (stays : ∀ i, B i x → B i (insert v x))
    (hx : accepts H B x) : accepts G B (insert v x) := by
  rcases hx with h | ⟨i, hb, ha⟩
  · exact Or.inl fun i => allows i (h i)
  · exact Or.inr ⟨i, stays i hb, allows i ha⟩

variable {k : ℕ}

open scoped Classical in
noncomputable def projection (F U : Finset (Finset V)) (c : Fin k ↪ V)
    (B : Fin k → Finset V → Prop) : Finset (Finset V) :=
  U.filter fun x => (∀ i, c i ∉ x) ∧ accepts (fun i a => insert (c i) a ∈ F) B x

/-- Any matching in the projection lifts to a matching in the original family. -/
theorem lift_matching (F U : Finset (Finset V)) (c : Fin k ↪ V)
    (B : Fin k → Finset V → Prop)
    (inter : ∀ i x y, B i x → B i y → ¬ Disjoint x y)
    (h : (projection F U c B).HasHypergraphMatching k) :
    F.HasHypergraphMatching k := by
  classical
  obtain ⟨M, sub, card, disj⟩ := h
  let e : Fin k ≃ M := (Fintype.equivFinOfCardEq (by simpa using card)).symm
  let X : Fin k → Finset V := fun i => (e i).val
  have info : ∀ i, (∀ j, c j ∉ X i) ∧
      accepts (fun j a => insert (c j) a ∈ F) B (X i) :=
    fun i => (mem_filter.mp (sub (e i).property)).2
  have free : Pairwise fun i j => Disjoint (X i) (X j) := by
    intro i j ne
    exact disj (e i).property (e j).property fun h => ne (e.injective (Subtype.ext h))
  obtain ⟨σ, good⟩ := assignment (fun j a => insert (c j) a ∈ F) B inter X free
    (fun i => (info i).2)
  let Y : Fin k → Finset V := fun i => insert (c (σ i)) (X i)
  have pair : Pairwise fun i j => Disjoint (Y i) (Y j) := by
    intro i j ne
    refine disjoint_insert_left.mpr ⟨?_, disjoint_insert_right.mpr ⟨(info i).1 _, free ne⟩⟩
    change c (σ i) ∉ insert (c (σ j)) (X j)
    simp only [mem_insert, not_or]
    exact ⟨fun h => ne (σ.injective (c.injective h)), (info j).1 _⟩
  have inj : Function.Injective Y := by
    intro i j h
    by_contra ne
    have mem : c (σ i) ∈ Y i := mem_insert_self _ _
    exact disjoint_left.mp (pair ne) mem (h ▸ mem)
  refine ⟨univ.image Y, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact good i
  · rw [card_image_of_injective _ inj]
    simp
  · intro x hx y hy ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact pair fun h => ne (congrArg Y h)

/-- The deleted labels must be distinct. The selectors can be any existing labels. -/
theorem projected_free (F U : Finset (Finset V)) (c : Fin k ↪ V) (z : Fin k → V)
    (free : ¬ F.HasHypergraphMatching k) :
    ¬ (projection F U c (fun i a => z i ∈ a)).HasHypergraphMatching k := by
  intro h
  apply free
  apply lift_matching F U c (fun i a => z i ∈ a) _ h
  intro i x y a b d
  exact disjoint_left.mp d a b


end Erdos1020.Selector
end FileSelector

/- Erdos1020General/SelectorBound.lean -/
section FileSelectorBound
/-! A chord bound for the unshifted selector. The roles have the same
distinguished point. The intersecting witnesses may overlap. -/

namespace Erdos1020
open Finset Twin

namespace LastShift
variable {q k d : ℕ}

theorem chord (hk : 1 ≤ k) (pop : q = k*(d+1)-1) (ls : LSStatement k (d+1))
    (F : Family (q+1)) (u : ∀ X ∈ F, X.card = d+1)
    (free : ¬ F.HasHypergraphMatching k) (ins : Insertion F (Fin.last q)) :
    (part F false).card * star q (k-1) d + (part F true).card * (q-(k-1)).choose (d+1) ≤
      q.choose (d+1) * star q (k-1) d := by
  obtain ⟨G,sh,v,safe,size⟩ := shift q k (d+1) F u free ins
  rw [← size false,← size true]
  have sub := first_link hk sh v safe
  subst q
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sub)) _)
    (ls _ (part_shifted sh false) (delete_uniform v))

end LastShift

namespace Selector
variable {q k d : ℕ}

abbrev Roles (q k : ℕ) := Fin k → Finset (Fin (q+1)) → Prop

def CrossDependent (d : ℕ) (A : Roles q k) : Prop :=
  ∀ X : Fin k → Finset (Fin (q+1)), (∀ i, (X i).card = d+1 ∧ A i (X i)) →
    (Pairwise fun i j => Disjoint (X i) (X j)) → False

def Inserts (A : Roles q k) : Prop :=
  ∀ i Y, A i Y → Fin.last q ∈ Y → ∀ a, a ∉ Y → A i (insert a (Y.erase (Fin.last q)))

open scoped Classical in
noncomputable def selected (d : ℕ) (A B : Roles q k) : Family (q+1) :=
  (layer (q+1) (d+1)).filter (accepts A B)

theorem mem_selected {A B : Roles q k} {Y : Finset (Fin (q+1))} :
    Y ∈ selected d A B ↔ Y.card = d+1 ∧ accepts A B Y := by
  classical
  simp [selected]

theorem selected_free {A B : Roles q k} (cross : CrossDependent d A)
    (inter : ∀ i X Y, B i X → B i Y → ¬ Disjoint X Y) :
    ¬ (selected d A B).HasHypergraphMatching k := by
  classical
  rintro ⟨M,sub,num,pair⟩
  let e : Fin k ≃ M := (Fintype.equivFinOfCardEq (by simpa using num)).symm
  let X : Fin k → Finset (Fin (q+1)) := fun i => (e i).val
  have info (i) : (X i).card = d+1 ∧ accepts A B (X i) :=
    mem_selected.mp (sub (e i).property)
  have dis : Pairwise fun i j => Disjoint (X i) (X j) := by
    intro i j ne
    exact pair (e i).property (e j).property (fun h => ne (e.injective (Subtype.ext h)))
  obtain ⟨σ,good⟩ := assignment A B inter X dis (fun i => (info i).2)
  apply cross (fun i => X (σ.symm i))
  · intro i
    exact ⟨(info _).1,by simpa using good (σ.symm i)⟩
  intro i j ne
  exact dis (fun h => ne (σ.symm.injective h))

theorem selected_insertion {A B : Roles q k} (ins : Inserts A) (keep : Inserts B) :
    LastShift.Insertion (selected d A B) (Fin.last q) := by
  intro X hx hz a off
  obtain ⟨num,test⟩ := mem_selected.mp hx
  refine mem_selected.mpr ⟨?_,?_⟩
  · rw [card_insert_of_notMem (fun m => off (mem_of_mem_erase m)),card_erase_add_one hz,num]
  rcases test with all | ⟨i,bi,ai⟩
  · exact .inl (fun i => ins i X (all i) hz a off)
  exact .inr ⟨i,keep i X bi hz a off,ins i X ai hz a off⟩

/-- Each selector consists of all rows meeting one particular ordinary label. -/
def site (z : Fin k → Fin q) : Roles q k := fun i X => (z i).castSucc ∈ X

theorem site_inserts (z : Fin k → Fin q) : Inserts (site z) := by
  intro i Y hy _ a _
  exact mem_insert_of_mem (mem_erase.mpr ⟨(Fin.castSucc_lt_last (z i)).ne,hy⟩)

theorem site_chord (hk : 1 ≤ k) (pop : q = k*(d+1)-1) (ls : LSStatement k (d+1))
    {A : Roles q k} (cross : CrossDependent d A) (ins : Inserts A) (z : Fin k → Fin q) :
    (part (selected d A (site z)) false).card * star q (k-1) d +
    (part (selected d A (site z)) true).card * (q-(k-1)).choose (d+1) ≤
      q.choose (d+1) * star q (k-1) d := by
  apply LastShift.chord hk pop ls _ (fun _ m => (mem_selected.mp m).1)
  · apply selected_free cross
    exact fun i X Y hx hy dis => disjoint_left.mp dis hx hy
  exact selected_insertion ins (site_inserts z)

end Selector
end Erdos1020
end FileSelectorBound

/- Erdos1020General/SelectorCount.lean -/
section FileSelectorCount
/-! Count the injective assignments avoiding a fixed row in the
specified roles. The image of those roles has equal-size fibres. -/

namespace Erdos1020.Selector
open Finset
variable {q k : ℕ}

noncomputable def avoiding (I : Finset (Fin k)) (X : Finset (Fin q)) :
    Finset (Fin k ↪ Fin q) :=
  univ.filter fun z => Disjoint (I.map z) X

def ExactAvoidance (q k : ℕ) : Prop :=
  ∀ I : Finset (Fin k), ∀ X : Finset (Fin q),
    (avoiding I X).card * q.choose I.card =
       Fintype.card (Fin k ↪ Fin q) * (q-X.card).choose I.card

private lemma transport {S T : Finset (Fin q)} (e : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin q), S.map σ.toEmbedding = T := by
  let f := equivOfCardEq e
  obtain ⟨σ,h⟩ := Equiv.Perm.exists_extending_pair (fun i : S => i.val)
    (fun i : S => (f i).val) Subtype.val_injective (Subtype.val_injective.comp f.injective)
  refine ⟨σ,?_⟩
  ext i
  rw [mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    change σ j ∈ T
    rw [show σ j = (f ⟨j,hj⟩).val from h ⟨j,hj⟩]
    exact (f ⟨j,hj⟩).property
  intro hi
  obtain ⟨j,rfl'⟩ := f.surjective ⟨i,hi⟩
  exact ⟨j.val,j.property,(h j).trans (congrArg Subtype.val rfl')⟩

private lemma constant_fibre (I : Finset (Fin k)) {S T : Finset (Fin q)}
    (e : S.card = T.card) :
    #{z : Fin k ↪ Fin q | I.map z = S} = #{z : Fin k ↪ Fin q | I.map z = T} := by
  obtain ⟨σ,rfl⟩ := transport e
  refine card_bij (fun z _ => z.trans σ.toEmbedding) ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter,mem_univ,true_and] at hz ⊢
    rw [← map_map,hz]
  · intro z _ w _ h
    apply Function.Embedding.ext
    intro i
    exact σ.injective (congrArg (fun z : Fin k ↪ Fin q => z i) h)
  intro w hw
  have inv : (w.trans σ.symm.toEmbedding).trans σ.toEmbedding = w := by
    ext i
    simp
  refine ⟨w.trans σ.symm.toEmbedding,?_,inv⟩
  simp only [mem_filter,mem_univ,true_and] at hw ⊢
  apply map_injective σ.toEmbedding
  rwa [map_map,inv]

private lemma pool_card (I : Finset (Fin k)) (U : Finset (Fin q))
    {S : Finset (Fin q)} (sz : S.card = I.card) :
    #{z : Fin k ↪ Fin q | I.map z ⊆ U} =
      U.card.choose I.card * #{z : Fin k ↪ Fin q | I.map z = S} := by
  have maps : Set.MapsTo (fun z : Fin k ↪ Fin q => I.map z)
      ↑(univ.filter (fun z : Fin k ↪ Fin q => I.map z ⊆ U)) ↑(U.powersetCard I.card) := by
    intro z hz
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hz).2,card_map z⟩
  rw [card_eq_sum_card_fiberwise maps,← card_powersetCard]
  apply sum_const_nat
  intro T mem
  obtain ⟨sub,sz'⟩ := mem_powersetCard.mp mem
  rw [← constant_fibre I (sz'.trans sz.symm)]
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun e => ⟨e ▸ sub,e⟩⟩

theorem exact_avoidance (hk : k ≤ q) : ExactAvoidance q k := by
  intro I X
  have le : I.card ≤ (univ : Finset (Fin q)).card := by
    simpa using (card_le_univ I).trans (show Fintype.card (Fin k) ≤ q by simpa)
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq le
  have total := pool_card I univ sz
  simp at total
  have part := pool_card I Xᶜ sz
  simp only [subset_compl_iff_disjoint_right,card_compl,Fintype.card_fin] at part
  unfold avoiding
  rw [part,total]
  ac_rfl

end Erdos1020.Selector
end FileSelectorCount

/- Erdos1020General/SelectorAverage.lean -/
section FileSelectorAverage
/-! Average the two-layer chord over all injective assignments of sites.
The resulting inequality has cleared layer normalizations. -/

namespace Erdos1020.Selector
open Finset Twin
variable {q k d : ℕ}

open scoped Classical in
noncomputable def good (A : Roles q k) (t : Bool) (X : Finset (Fin q)) :
    Finset (Fin k) := univ.filter fun i => A i (liftEdge t X)

noncomputable def miss (A : Roles q k) (t : Bool) (X : Finset (Fin q)) : ℚ :=
  if (good A t X).card = k then 0
  else ((q-X.card).choose (good A t X).card : ℚ) / q.choose (good A t X).card

def AverageBound (q k d : ℕ) (A : Roles q k) : Prop :=
  (q.choose d : ℚ) * (q-(k-1)).choose (d+1) ≤
    (∑ X ∈ layer q (d+1), miss A false X) * star q (k-1) d +
    (∑ X ∈ layer q d, miss A true X) * (q-(k-1)).choose (d+1)

private lemma full (A : Roles q k) (t : Bool) (X : Finset (Fin q)) :
    (good A t X).card = k ↔ ∀ i, A i (liftEdge t X) := by
  classical
  have e := card_eq_iff_eq_univ (good A t X)
  rw [Fintype.card_fin] at e
  rw [e]
  simp [good,eq_univ_iff_forall]

private lemma off (A : Roles q k) (t : Bool) (X : Finset (Fin q)) (z : Fin k ↪ Fin q)
    (size : (liftEdge t X).card = d+1) :
    X ∉ part (selected d A (site z)) t ↔
      (good A t X).card ≠ k ∧ Disjoint ((good A t X).map z) X := by
  classical
  rw [mem_part,mem_selected,and_iff_right size,accepts,not_or,← full]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply disjoint_left.mpr
    intro x hx inX
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact h ⟨i,old.mpr inX,(mem_filter.mp hi).2⟩
  rintro dis ⟨i,hit,test⟩
  exact disjoint_left.mp dis (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,test⟩,rfl⟩) (old.mp hit)

/-- The miss cost is exact for every row, including those accepted by
every role. Only the ordinary points of a row are used. -/
theorem per_row (hk : k ≤ q) (A : Roles q k) (t : Bool) (X : Finset (Fin q))
    (size : (liftEdge t X).card = d+1) :
    (∑ z : Fin k ↪ Fin q, if X ∉ part (selected d A (site z)) t then (1:ℚ) else 0) =
      Fintype.card (Fin k ↪ Fin q) * miss A t X := by
  classical
  rw [sum_boole,miss]
  split_ifs with h
  · have all (z : Fin k ↪ Fin q) : X ∈ part (selected d A (site z)) t :=
      mem_part.mpr (mem_selected.mpr ⟨size,.inl ((full _ _ _).mp h)⟩)
    simp only [all,not_true_eq_false,filter_false,card_empty,Nat.cast_zero,mul_zero]
  have e : univ.filter (fun z : Fin k ↪ Fin q => X ∉ part (selected d A (site z)) t) =
      avoiding (good A t X) X := by
    ext z
    simp only [avoiding,mem_filter,off A t X z size,and_iff_right (show (good A t X).card ≠ k from h)]
  rw [e,← mul_div_assoc]
  have le : (good A t X).card ≤ q := (card_le_univ _).trans (by simpa)
  apply (eq_div_iff (by exact_mod_cast (Nat.choose_pos le).ne')).mpr
  exact_mod_cast exact_avoidance hk (good A t X) X

private lemma layer_sum (hk : k ≤ q) (A : Roles q k) (j : ℕ) (t : Bool)
    (size : ∀ X : Finset (Fin q), (liftEdge t X).card = d+1 ↔ X.card = j) :
    (∑ z : Fin k ↪ Fin q, ((q.choose j : ℚ) - (part (selected d A (site z)) t).card)) =
      Fintype.card (Fin k ↪ Fin q) * ∑ X ∈ layer q j, miss A t X := by
  classical
  have count (z : Fin k ↪ Fin q) :
      (q.choose j : ℚ) - (part (selected d A (site z)) t).card =
      ∑ X ∈ layer q j, if X ∉ part (selected d A (site z)) t then (1:ℚ) else 0 := by
    rw [sum_boole,sub_eq_iff_eq_add',← Nat.cast_add]
    apply congrArg Nat.cast
    have sub : part (selected d A (site z)) t ⊆ layer q j := fun X h =>
      in_layer.mpr ((size X).mp (mem_selected.mp (mem_part.mp h)).1)
    have h := card_filter_add_card_filter_not (s := layer q j)
      (fun X => X ∈ part (selected d A (site z)) t)
    rw [filter_mem_eq_inter,inter_eq_right.mpr sub,layer_size] at h
    exact h.symm
  simp_rw [count]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun X hx => per_row hk A t X ((size X).mpr (in_layer.mp hx))

/-- The expected missed density, with the smaller chord's weights,
is at least its lower-layer weight. -/
theorem average (hk : 1 ≤ k) (pop : q = k*(d+1)-1) (room : k ≤ q)
    (ls : LSStatement k (d+1)) {A : Roles q k} (cross : CrossDependent d A) (ins : Inserts A) :
    AverageBound q k d A := by
  classical
  let _ : Nonempty (Fin k ↪ Fin q) := ⟨Fin.castLEEmb room⟩
  have pos : (0:ℚ) < Fintype.card (Fin k ↪ Fin q) := by exact_mod_cast Fintype.card_pos
  unfold AverageBound
  apply (mul_le_mul_iff_right₀ pos).mp
  conv_rhs => rw [mul_add,← mul_assoc,← mul_assoc]
  rw [← layer_sum (d := d) room A (d+1) false (by simp [liftEdge]),
    ← layer_sum (d := d) room A d true (by simp [liftEdge]),
    sum_mul,sum_mul,← sum_add_distrib]
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  have bound : ((part (selected d A (site z)) false).card : ℚ) * star q (k-1) d +
       (part (selected d A (site z)) true).card * (q-(k-1)).choose (d+1) ≤
       (q.choose (d+1) : ℚ) * star q (k-1) d := by
    exact_mod_cast site_chord hk pop ls cross ins z
  linarith only [bound]

end Erdos1020.Selector
end FileSelectorAverage

/- Erdos1020General/TraceRoles.lean -/
section FileTraceRoles
/-! A table of roles labelled by c, with remaining ordinary points e.
This applies both after an exterior row and at a single exterior label. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q k d : ℕ} {G L : Family n} {c : Fin k ↪ Fin n} {e : Fin q ↪ Fin n}

def eraseLast (Y : Row (q+1)) : Row q := univ.filter (fun i => i.castSucc ∈ Y)

def rowAt (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) (i : Fin k) (X : Row q) :=
  insert (c i) (X.map e)

def roles (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) (G L : Family n) : Selector.Roles q k :=
  fun i Y => rowAt c e i (eraseLast Y) ∈ (if Fin.last q ∈ Y then L else G)

def Separate (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) := ∀ i j, c i ≠ e j

def territory (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) := univ.map c ∪ univ.map e

def Safe (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) (G L : Family n) :=
  ∀ Y ∈ L, Y ⊆ territory c e →
    ¬ (G.filter fun X => Disjoint X Y ∧ X ⊆ territory c e).HasHypergraphMatching (k-1)

@[simp] theorem eraseLast_lift (t : Bool) (X : Row q) :
    eraseLast (Twin.liftEdge t X) = X := by
  ext i
  simp [eraseLast]

@[simp] theorem roles_upper (i : Fin k) (X : Row q) :
    roles c e G L i (Twin.liftEdge false X) ↔ rowAt c e i X ∈ G := by
  simp only [roles,eraseLast_lift,ite_eq_right (by simp [Twin.liftEdge] :
    Fin.last q ∉ Twin.liftEdge false X)]

@[simp] theorem roles_lower (i : Fin k) (X : Row q) :
    roles c e G L i (Twin.liftEdge true X) ↔ rowAt c e i X ∈ L := by
  simp only [roles,eraseLast_lift,ite_eq_left (by simp [Twin.liftEdge] :
    Fin.last q ∈ Twin.liftEdge true X)]

theorem Separate.fresh (s : Separate c e) (i : Fin k) (X : Row q) : c i ∉ X.map e := by
  intro h
  obtain ⟨j,_,hj⟩ := mem_map.mp h
  exact s i j hj.symm

theorem rowAt_sub (i : Fin k) (X : Row q) : rowAt c e i X ⊆ territory c e :=
  insert_subset (mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
    ((map_subset_map.mpr (subset_univ _)).trans subset_union_right)

theorem Separate.inserts (s : Separate c e) (ins : Twin.Completes G L) :
    Selector.Inserts (roles c e G L) := by
  intro i Y hy last a off
  induction a using Fin.lastCases with
  | last => exact (off last).elim
  | cast j =>
    have new : Fin.last q ∉ insert j.castSucc (Y.erase (Fin.last q)) := by
      simp [(Fin.castSucc_lt_last j).ne.symm]
    have strip : eraseLast (insert j.castSucc (Y.erase (Fin.last q))) = insert j (eraseLast Y) := by
      ext l
      simp [eraseLast]
    rw [roles,ite_eq_left last] at hy
    rw [roles,ite_eq_right new,strip,rowAt,map_insert,insert_comm]
    apply ins _ hy
    simp [rowAt,(s i j).symm,eraseLast,off]

theorem Separate.pair (s : Separate c e) {X : Fin k → Row (q+1)}
    (dis : Pairwise fun i j => Disjoint (X i) (X j)) :
    Pairwise fun i j => Disjoint (rowAt c e i (eraseLast (X i)))
      (rowAt c e j (eraseLast (X j))) := by
  intro i j ne
  refine disjoint_insert_left.mpr ⟨by simp [rowAt,c.injective.ne ne,s.fresh],
    disjoint_insert_right.mpr ⟨s.fresh _ _,?_⟩⟩
  apply disjoint_left.mpr
  intro a hi hj
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hi
  obtain ⟨v,hv,eq⟩ := mem_map.mp hj
  obtain rfl := e.injective eq
  exact disjoint_left.mp (dis ne) (mem_filter.mp hb).2 (mem_filter.mp hv).2

theorem last_in (pop : q+1 = k*(d+1)) (X : Fin k → Row (q+1))
    (num : ∀ i, (X i).card = d+1) (dis : Pairwise fun i j => Disjoint (X i) (X j)) :
    ∃ i, Fin.last q ∈ X i := by
  have full : univ.biUnion X = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_biUnion (fun _ _ _ _ ne => dis ne),sum_const_nat (fun i _ => num i),
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,pop]
  have z : Fin.last q ∈ univ.biUnion X := full.symm ▸ mem_univ _
  simpa using mem_biUnion.mp z

theorem Separate.cross (s : Separate c e) (safe : Safe c e G L) (pop : q+1 = k*(d+1)) :
    Selector.CrossDependent d (roles c e G L) := by
  intro X hx dis
  obtain ⟨j,hj⟩ := last_in pop X (fun i => (hx i).1) dis
  let Y := fun i => rowAt c e i (eraseLast (X i))
  have ok : Y j ∈ L := by simpa [roles,hj,Y] using (hx j).2
  have pair : Pairwise fun a b => Disjoint (Y a) (Y b) := s.pair dis
  have inj : Function.Injective Y := by
    intro a b h
    by_contra ne
    have mem : c a ∈ Y a := mem_insert_self _ _
    exact disjoint_left.mp (pair ne) mem (h ▸ mem)
  apply safe _ ok (rowAt_sub _ _)
  refine ⟨(univ.erase j).image Y,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have ne := (mem_erase.mp hi).1
    have off : Fin.last q ∉ X i := fun hit => disjoint_left.mp (dis ne) hit hj
    exact mem_filter.mpr ⟨by simpa [roles,off,Y] using (hx i).2,pair ne,rowAt_sub _ _⟩
  · rw [card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  intro a ha b hb ne
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  exact pair fun h => ne (congrArg Y h)

end Erdos1020.Slice.Traces
end
end FileTraceRoles
