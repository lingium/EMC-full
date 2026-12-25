module

public import Vendor.Erdos1020General.Group15OppositeSlack
public import Vendor.Erdos1020General.Group14LayerTest

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/MarkCount.lean -/
section FileMarkCount
/-! The sum of the failure charges on the marks counts each failure
with its multiplicity. Singleton failures are the only ones of
multiplicity one. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s d m r : ℕ} {M T : Row n} {f : Row n → ℝ}

def countMark (M X : Row n) := (M ∩ X).card
def share (s : ℕ) (M T : Row n) (f : Row n → ℝ) (d : ℕ) :=
  chance s M.card T.card d * block s d M (fun X => 1-f X) T

theorem count_eq {J X : Row n} (hd : Disjoint M T) (hj : J ⊆ M) (hx : X ⊆ T) :
    countMark M (J ∪ X) = J.card := by
  rw [countMark,inter_union_distrib_left,inter_eq_right.mpr hj,
    disjoint_iff_inter_eq_empty.mp (hd.mono_right hx),union_empty]

theorem count_empty {X : Row n} (hd : Disjoint M T) (hx : X ⊆ T) : countMark M X = 0 := by
  rw [countMark,disjoint_iff_inter_eq_empty.mp (hd.mono_right hx),card_empty]

theorem count_block (hd : Disjoint M T) (s d : ℕ) (w : ℕ → ℝ) (f : Row n → ℝ) :
    block s d M (fun X => w (countMark M X)*f X) T = w d * block s d M f T := by
  rw [block,block,← avg_mul_left]
  refine avg_congr fun J hj => ?_
  obtain ⟨jm,sz⟩ := mem_powersetCard.mp hj
  rw [← avg_mul_left]
  exact avg_congr fun X hx => by rw [count_eq hd jm (mem_powersetCard.mp hx).1,sz]

theorem split_count (hd : Disjoint M T) (s : ℕ) (w : ℕ → ℝ) (f : Row n → ℝ) :
    avg (layer s (M ∪ T)) (fun X => w (countMark M X)*f X) =
      w 0 * (avoid s M.card T.card * avg (layer s T) f) +
      ∑ d ∈ Icc 1 (min s M.card), w d * (chance s M.card T.card d*block s d M f T) := by
  rw [sampling hd,hits]
  congr 1
  · rw [mul_left_comm (w 0)]
    congr 1
    rw [← avg_mul_left]
    exact avg_congr fun X hx => by rw [count_empty hd (mem_powersetCard.mp hx).1]
  exact sum_congr rfl fun d _ => by rw [count_block hd,mul_left_comm]

theorem count_indicator (M X : Row n) :
    ∑ i ∈ M, atLabel i X = (countMark M X:ℝ) := by
  simp only [atLabel,← sum_filter,countMark,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]

theorem count_sum (hd : Disjoint M T) (all : M ∪ T = univ) (s : ℕ) (f : Row n → ℝ) :
    ∑ i ∈ M, missSite s f i =
      ∑ d ∈ Icc 1 (min s M.card), (d:ℝ)*share s M T f d := by
  have a := split_count hd s (fun d => (d:ℝ)) (fun X => 1-f X)
  rw [all,Nat.cast_zero,zero_mul,zero_add] at a
  refine Eq.trans ?_ a
  unfold missSite site ip dot space
  rw [← K5M2.avg_sum_fn (layer s univ) M (fun i X => (1-f X)*atLabel i X)]
  exact avg_congr fun X _ => by rw [← mul_sum,count_indicator,mul_comm]

theorem share_nn (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (M T : Row n) (d : ℕ) :
    0 ≤ share s M T f d :=
  mul_nonneg (chance_nn _ _ _ _) (block_range rf M T s d).1

theorem count_bounds (hd : Disjoint M T) (all : M ∪ T = univ)
    (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) :
    2*loss s T.card M f T-chance s M.card T.card 1*single s M f T ≤
      ∑ i ∈ M, missSite s f i ∧
    ∑ i ∈ M, missSite s f i ≤ s*loss s T.card M f T := by
  rw [count_sum hd all]
  have z : loss s T.card M f T = ∑ d ∈ Icc 1 (min s M.card), share s M T f d := rfl
  change 2*loss s T.card M f T-share s M T f 1 ≤ _ ∧ _
  rw [z,mul_sum,mul_sum]
  constructor
  · rw [sub_le_comm,← sum_sub_distrib]
    apply le_trans (b := ∑ d ∈ Icc 1 (min s M.card), if d=1 then share s M T f 1 else 0)
    · refine sum_le_sum fun d hd' => ?_
      split
      · subst d
        push_cast
        exact le_of_eq (by ring)
      have t := (mem_Icc.mp hd').1
      have u : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right u (share_nn rf _ _ _ _))
    rw [sum_ite_eq']
    split
    · exact le_rfl
    exact share_nn rf _ _ _ _
  exact sum_le_sum fun d h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_min_iff.mp (mem_Icc.mp h).2).1)
      (share_nn rf _ _ _ _)

end Erdos1020.Slice.Traces
end
end FileMarkCount

/- Erdos1020General/MarkPaid.lean -/
section FileMarkPaid
/-! Scale the upper charges to put both layers in units of the lower
one. The difference of their expenditures from the star cancels. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def lossTop (m r : ℕ) (T : Row n) (G : Family n) (H : Row n → ℝ) :=
  (1-lowerFail (m+1) r)*avg (layer r T) (ind G) -
    upWeight (m+1) r*(excess r G H-eMin (m+1) r)

def lossLow (m r : ℕ) (T : Row n) (G : Family n) (H : Row n → ℝ) :=
  lowerFail (m+1) r*avg (layer (r-1) T) H +
    upWeight (m+1) r*(excess r G H-eMin (m+1) r)

def feeTop (m r : ℕ) := price (m+1) r * lowerFail (m+1) r
def feeLow (m r : ℕ) := retention m r * lowerFail (m+1) r

theorem Frame.pay (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    lossTop m r T G H = price (m+1) r * loss r T.card M (ind G) T ∧
    lossLow m r T G H = loss (r-1) T.card M H T := by
  have u := p.room
  have hm := p.hm
  have hr := p.hr
  have h : 2 ≤ m+1 := by omega
  have t : 2 ≤ r := by omega
  have a := star_line h t
  have b := failure_ratio h t
  change lowerFail (m+1) r - failure (m+1) r = _ at b
  rw [loss_eq p.order.disjoint (by omega : r ≤ T.card),loss_eq p.order.disjoint (by omega : r-1 ≤ T.card),
    p.all,p.old.1,p.old.2]
  change lossTop m r T G H = price (m+1) r * (1-failure (m+1) r+
    failure (m+1) r*avg (layer r T) (ind G)-mean r (ind G)) ∧
    lossLow m r T G H = 1-lowerFail (m+1) r+lowerFail (m+1) r*avg (layer (r-1) T) H-mean (r-1) H
  rw [o.densities.1,o.densities.2,lossTop,lossLow]
  constructor
  · have c : price (m+1) r*lowWeight (m+1) r = upWeight (m+1) r :=
      div_mul_cancel₀ _ (low_pos h t).ne'
    linarith only [congrArg (price (m+1) r * ·) a,
      congrArg (· * avg (layer r T) (ind G)) (price_eq h t),
      congrArg (· * (excess r G H-eMin (m+1) r)) c]
  rw [upWeight] at a ⊢
  linarith only [a,b]

theorem Frame.fees (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    feeTop m r*single r M (ind G) T ≤ lossTop m r T G H ∧
    feeLow m r*single (r-1) M H T ≤ lossLow m r T G H := by
  have hm := p.hm
  have hr := p.hr
  have h : 1 ≤ M.card := by rw [p.size]; omega
  rw [(p.pay o).1,(p.pay o).2,feeTop,feeLow,← p.singles.2,← p.singles.1,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (singleton_cost (ind_range G) h (by omega) T)
    (price_pos (by omega) (by omega)).le,singleton_cost o.range h (by omega) T⟩

theorem Frame.spent (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    lossTop m r T G H + lossLow m r T G H = mass m r G H T := by
  have h := p.room
  rw [gain_mean (by omega),lossTop,lossLow]
  ring

def markMean (m r : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) :=
  avg M (label m r G H)
def markScale (n m r : ℕ) := kap n r * m

theorem Frame.mark_sum (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    markScale n m r*(pointCap m r G H-markMean m r M G H) =
      upperDebit m r*(∑ i ∈ M, missSite r (ind G) i) +
      lowerDebit m r*(∑ i ∈ M, missSite (r-1) H i) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  simp_rw [← p.point_budget G H]
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,K5M2.sum_eq_card_mul_avg,
    p.size,markMean,markScale]
  ring

theorem Frame.sum_loss (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    paidUpper m r*(2*lossTop m r T G H-feeTop m r*single r M (ind G) T) +
      lowerDebit m r*(2*lossLow m r T G H-feeLow m r*single (r-1) M H T) ≤
      markScale n m r*(pointCap m r G H-markMean m r M G H) ∧
    markScale n m r*(pointCap m r G H-markMean m r M G H) ≤
      r*(paidUpper m r*lossTop m r T G H) + ((r-1:ℕ):ℝ)*(lowerDebit m r*lossLow m r T G H) := by
  have hr := p.hr
  have b : 2 ≤ r := by omega
  have pos := debit_pos p.hm b
  have e := count_bounds p.order.disjoint p.all (ind_range G) r
  have f := count_bounds p.order.disjoint p.all o.range (r-1)
  rw [p.mark_sum,(p.pay o).1,(p.pay o).2,feeTop,feeLow,← p.singles.2,← p.singles.1,
    ← debit_eq p.hm b]
  rw [← debit_eq p.hm b] at pos
  constructor
  · refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left e.1 pos.1.le)
      (mul_le_mul_of_nonneg_left f.1 pos.2.1.le))
    ring
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left e.2 pos.1.le)
    (mul_le_mul_of_nonneg_left f.2 pos.2.1.le)) (le_of_eq ?_)
  ring

end Erdos1020.Slice.Traces
end
end FileMarkPaid

/- Erdos1020General/MarkSite.lean -/
section FileMarkSite
/-! A point charge dominates the parts from zero and one mark.
Their exact contributions are a link and a singleton hit probability. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s r : ℕ} {M T : Row n} {f : Row n → ℝ} {i : Fin n}

def atMiss (f : Row n → ℝ) (i : Fin n) (X : Row n) := (1-f X)*atLabel i X

theorem atMiss_nn (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (i : Fin n) (X : Row n) :
    0 ≤ atMiss f i X :=
  mul_nonneg (sub_nonneg.mpr (rf X).2) (by unfold atLabel; split <;> norm_num)

theorem Frame.site_parts (p : Frame m r M T) (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hs : 1 ≤ s) (i : Fin n) :
    avoid s M.card T.card * avg (layer s T) (atMiss f i) +
      chance s M.card T.card 1 * block s 1 M (atMiss f i) T ≤ missSite s f i := by
  have hm := p.hm
  have h : 1 ≤ M.card := by rw [p.size]; omega
  change _ ≤ avg (layer s univ) (atMiss f i)
  rw [← p.all,sampling p.order.disjoint]
  apply add_le_add_right
  exact single_le_sum (f := fun d => chance s M.card T.card d * block s d M (atMiss f i) T)
    (fun d _ => mul_nonneg (chance_nn _ _ _ _)
      (div_nonneg (sum_nonneg fun J _ => div_nonneg
        (sum_nonneg fun X _ => atMiss_nn rf i (J ∪ X)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    (mem_Icc.mpr ⟨le_rfl,le_min hs h⟩)

theorem mark_block (hd : Disjoint M T) (hi : i ∈ M) (s : ℕ) (f : Row n → ℝ) :
    block s 1 M (atMiss f i) T = lastCost s i f T / M.card := by
  rw [block,layer,powersetCard_one,K5M2.avg_map,avg,sum_eq_single_of_mem i hi]
  · congr 1
    refine avg_congr fun X _ => ?_
    simp [atMiss,atLabel,worst]
  intro j _ ne
  have e : ∀ X ∈ layer (s-1) T, atMiss f i ({j} ∪ X) = 0 := by
    intro X hx
    have ix := disjoint_left.mp (hd.mono_right (mem_powersetCard.mp hx).1) hi
    simp [atMiss,atLabel,ne.symm,ix]
  exact (avg_congr e).trans (by simp [avg])

theorem Frame.mark_part (p : Frame m r M T) (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hs : 1 ≤ s) (hi : i ∈ M) :
    chance s M.card T.card 1 * lastCost s i f T ≤ (m:ℝ) * missSite s f i := by
  have h := p.site_parts rf hs i
  have hm := p.hm
  rw [mark_block p.order.disjoint hi,← mul_div_assoc,p.size] at h
  have z : 0 ≤ avoid s m T.card * avg (layer s T) (atMiss f i) :=
    mul_nonneg (by unfold avoid; positivity)
      (div_nonneg (sum_nonneg fun X _ => atMiss_nn rf i X) (Nat.cast_nonneg _))
  rw [p.size,mul_comm (m:ℝ),← div_le_iff₀ (by positivity)]
  exact (le_add_of_nonneg_left z).trans h

theorem site_avg (hi : i ∈ T) (hs : 1 ≤ s) (f : Row n → ℝ) :
    avg (layer s T) (fun X => f X*atLabel i X) = (s:ℝ)/T.card * link s f T i := by
  have z : avg (layer s (T.erase i)) (fun X => f X*atLabel i X) = 0 := by
    rw [avg,sum_eq_zero,zero_div]
    intro X hx
    have miss : i ∉ X := fun h => notMem_erase i T ((mem_powersetCard.mp hx).1 h)
    simp [atLabel,miss]
  rw [condition hi hs,z]
  simp [link,atLabel]

theorem site_zero (hi : i ∈ T) (hs : 1 ≤ s) (ht : s ≤ T.card) (f : Row n → ℝ) :
    avg (layer s T) (atMiss f i) = (s:ℝ)/T.card * (1-link s f T i) := by
  have v : s-1 ≤ (T.erase i).card := by rw [card_erase_of_mem hi]; omega
  unfold atMiss
  rw [site_avg hi hs (fun X => 1-f X),link,link,avg_sub,avg_const (powersetCard_nonempty.mpr v)]

theorem site_one (hd : Disjoint M T) (hi : i ∈ T) (hs : 2 ≤ s) (f : Row n → ℝ) :
    block s 1 M (atMiss f i) T = hitCost s M f T i := by
  rw [hitCost,← site_avg hi (by omega : 1 ≤ s-1),block,avg_swap]
  refine avg_congr fun X _ => ?_
  rw [layer,powersetCard_one,K5M2.avg_map,failed,← avg_mul_right]
  refine avg_congr fun j hj => ?_
  have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp hd hj hi
  simp [atMiss,atLabel,ne]

theorem Frame.ordinary_part (p : Frame m r M T) (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hs : 2 ≤ s) (ht : s ≤ T.card) (hi : i ∈ T) :
    avoid s M.card T.card * ((s:ℝ)/T.card*(1-link s f T i)) +
      chance s M.card T.card 1 * hitCost s M f T i ≤ missSite s f i := by
  rw [← site_zero hi (by omega) ht,← site_one p.order.disjoint hi hs]
  exact p.site_parts rf (by omega) i

end Erdos1020.Slice.Traces
end
end FileMarkSite

/- Erdos1020General/MarkCharge.lean -/
section FileMarkCharge
/-! Charges at a fixed mark and at a fixed exterior label.
In the latter case the unit is kap times eta in the paper. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {i : Fin n}

def singleCharge (m r : ℕ) (u v : ℝ) :=
  paidUpper m r * feeTop m r * u + lowerDebit m r * feeLow m r * v

def offUnit (m r : ℕ) := lowerFail (m+1) r / (((m:ℝ)+1)*lowWeight (m+1) r)
def offGain (m r : ℕ) (u v : ℝ) :=
  upWeight m r*u+lowWeight m r*(1-xParam m*(1/(r:ℝ)))*v
def offCost (m r : ℕ) (u v : ℝ) :=
  offUnit m r*(1-lowWeight m r*xParam m*(1/(r:ℝ))-offGain m r u v)

theorem Frame.single_charge (p : Frame m r M T) (u v : ℝ) :
    singleCharge m r u v =
      upperDebit m r * (chance r M.card T.card 1 * u) +
      lowerDebit m r * (chance (r-1) M.card T.card 1 * v) := by
  have hr := p.hr
  rw [singleCharge,feeTop,feeLow,p.singles.1,p.singles.2,← debit_eq p.hm (by omega)]
  ring

theorem single_charge_nn (p : Frame m r M T) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ singleCharge m r u v := by
  have hr := p.hr
  have a := debit_pos p.hm (show 2 ≤ r by omega)
  rw [p.single_charge]
  exact add_nonneg (mul_nonneg a.1.le (mul_nonneg (chance_nn _ _ _ _) hu))
    (mul_nonneg a.2.1.le (mul_nonneg (chance_nn _ _ _ _) hv))

theorem Frame.mark_charge (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ M) :
    singleCharge m r (lastCost r i (ind G) T) (lastCost (r-1) i H T) ≤
      markScale n m r*(pointCap m r G H-label m r G H i) := by
  have hr := p.hr
  have a := debit_pos p.hm (show 2 ≤ r by omega)
  rw [p.single_charge,markScale,mul_comm (kap _ _),mul_assoc,p.point_budget]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (p.mark_part (ind_range G) (by omega : 1 ≤ r) hi) a.1.le)
    (mul_le_mul_of_nonneg_left (p.mark_part o.range (by omega : 1 ≤ r-1) hi) a.2.1.le))
    (le_of_eq ?_)
  ring

theorem Frame.off_rates (p : Frame m r M T) :
    upperDebit m r * (avoid r M.card T.card * ((r:ℝ)/T.card)) =
      offUnit m r * upWeight m r ∧
    lowerDebit m r * (avoid (r-1) M.card T.card * (((r-1:ℕ):ℝ)/T.card)) =
      offUnit m r * (lowWeight m r*(1-xParam m*(1/(r:ℝ)))) := by
  have hr := p.hr
  have hm := p.hm
  have b : 2 ≤ m+1 := by omega
  have z : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [p.old.1,p.old.2,fail_eq b (by omega),p.pop,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,upperDebit,lowerDebit,offUnit]
  constructor <;> field_simp

theorem Frame.off_charge (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ T) :
    offCost m r (link r (ind G) T i) (link (r-1) H T i) +
      singleCharge m r (hitCost r M (ind G) T i) (hitCost (r-1) M H T i) ≤
      kap n r*(pointCap m r G H-label m r G H i) := by
  have h := p.room
  have hr := p.hr
  have a := debit_pos p.hm (show 2 ≤ r by omega)
  have e := p.ordinary_part (ind_range G) (by omega : 2 ≤ r) (by omega) hi
  have f := p.ordinary_part o.range (by omega : 2 ≤ r-1) (by omega) hi
  rw [p.point_budget,p.single_charge]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left e a.1.le)
    (mul_le_mul_of_nonneg_left f a.2.1.le))
  rw [mul_add,mul_add,← mul_assoc (avoid _ _ _),← mul_assoc (avoid _ _ _),
    ← mul_assoc (upperDebit m r) (avoid _ _ _ * _),← mul_assoc (lowerDebit m r) (avoid _ _ _ * _),
    p.off_rates.1,p.off_rates.2]
  unfold offCost offGain upWeight
  ring

end Erdos1020.Slice.Traces
end
end FileMarkCharge

/- Erdos1020General/MarkCeiling.lean -/
section FileMarkCeiling
/-! The two uniform ceilings at all exterior labels. The inequality for
the largest exterior coefficient is obtained by taking the first label
in T. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m t r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {i j : Fin n}
  {a b d u v z : ℝ}

def eta (n m r : ℕ) := offUnit m r / kap n r

def conversion (m r : ℕ) := upWeight (m+1) r / (1-lowerFail (m+1) (r-1))

def exteriorCap (m r : ℕ) (G : Family n) (H : Row n → ℝ) (cost : ℝ) :=
  pointCap m r G H - eta n m r*(1-lowWeight m r*xParam m*(1/(r:ℝ))) +
    eta n m r * conversion m r * cost

theorem conversion_ineq (hm : 2 ≤ m) (hr : 3 ≤ r) (v0 : 0 ≤ v) (e : v ≤ u) :
    offGain m r u v ≤ conversion m r * ((1-lowerFail (m+1) (r-1))*u+lowerFail (m+1) (r-1)*v) := by
  have t : 2 ≤ r := by omega
  have k : 2 ≤ m+1 := by omega
  have lt := lower_lt k (show 2 ≤ r-1 by omega)
  have f := (weight_lower k t).trans (lower_mono k (by omega : 2 ≤ r-1) (Nat.sub_le r 1))
  have g : upWeight m r ≤ upWeight (m+1) r := by
    have d := Weights.delta hm t
    unfold upWeight
    linarith only [d,show 0 ≤ 1/(6*(m:ℝ)*(m+1)) by positivity]
  have z : 1 ≤ conversion m r := by
    rw [conversion,le_div_iff₀ (sub_pos.mpr lt),one_mul,upWeight]
    exact sub_le_sub_left f _
  have x : 0 ≤ lowWeight m r*(xParam m*(1/(r:ℝ))) := by
    have := low_pos hm t
    have := x_pos hm
    positivity
  have q : conversion m r*(1-lowerFail (m+1) (r-1)) = upWeight (m+1) r :=
    div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
  unfold offGain
  unfold upWeight at g q ⊢
  linarith only [mul_le_mul_of_nonneg_right g (sub_nonneg.mpr e),mul_le_mul_of_nonneg_right z v0,
    mul_nonneg x v0,congrArg (· * (u-v)) q]

theorem off_pos (hm : 2 ≤ m) (hr : 3 ≤ r) :
    0 < offUnit m r ∧ 0 < conversion m r := by
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r := by omega
  exact ⟨div_pos (lower_pos k t) (mul_pos (by positivity) (low_pos k t)),
    div_pos (up_pos k t) (sub_pos.mpr (lower_lt k (by omega)))⟩

theorem eta_eq (hm : 2 ≤ m) (n r : ℕ) :
    eta n m r = lowerFail (m+1) r / (markScale n m r*(1+xParam m)*lowWeight (m+1) r) := by
  have e : (m:ℝ)*(1+xParam m) = m+1 := by rw [xParam]; field_simp
  rw [eta,offUnit,markScale,mul_assoc (kap _ _),e,div_div]
  ring

theorem Frame.site_ceiling (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (hi : i ∈ T) (sharp : Bool) :
    label m (t+1) G H i ≤ exteriorCap m (t+1) G H (bills m t M T j G H 0 0 sharp) := by
  have hr := p.hr
  have h := p.room
  have a := p.off_charge o hi
  have f := single_charge_nn p (hit_nn (ind_range G) (t+1) M T i) (hit_nn o.range (t+1-1) M T i)
  have v0 : 0 ≤ link (t+1-1) H T i := (avg_range fun X _ => o.range _).1
  have e := link_increase o (by omega : 2 ≤ t+1) (by omega) hi
  have z : offGain m (t+1) (link (t+1) (ind G) T i) (link (t+1-1) H T i) ≤
      conversion m (t+1) * siteGain m t G H T i := conversion_ineq p.hm hr v0 e
  have pos := off_pos p.hm hr
  have b := z.trans (mul_le_mul_of_nonneg_left (p.site_uniform o l ls hi sharp) pos.2.le)
  have kn := kap_pos_nat (by omega : 0 < t+1) (off_size p.hm (by omega) p.ground).2.1
  have eq : kap n (t+1:ℕ) * eta n m (t+1) = offUnit m (t+1) := mul_div_cancel₀ _ kn.ne'
  apply le_of_mul_le_mul_left _ kn
  unfold exteriorCap
  rw [mul_add,mul_sub,← mul_assoc (kap _ _) (eta _ _ _),eq,
    ← mul_assoc (kap _ _) (eta _ _ _ * _),← mul_assoc (kap _ _) (eta _ _ _),eq]
  unfold offCost at a
  linarith only [a,f,mul_le_mul_of_nonneg_left b pos.1.le]

end Erdos1020.Slice.Traces
end
end FileMarkCeiling

/- Erdos1020General/MarkLinear.lean -/
section FileMarkLinear
/-! Sums against arbitrary label weights. Taking powers as weights
gives the formulas for link and budget matrices, even at power zero. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s : ℕ} {M T X : Row n}

def withMark (s : ℕ) (M T : Row n) (F : Fin n → Row n → ℝ) :=
  avg M fun i => avg (layer (s-1) T) fun Y => F i (insert i Y)

theorem one_block (s : ℕ) (M T : Row n) (f : Row n → ℝ) :
    block s 1 M f T = withMark s M T (fun _ => f) := by
  rw [block,layer,powersetCard_one,K5M2.avg_map]
  simp [withMark]

theorem sum_label (sub : X ⊆ T) (u : Fin n → ℝ) :
    ∑ i ∈ T, u i * atLabel i X = lin u X := by
  simp only [atLabel,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,lin]

theorem link_lin (hs : 1 ≤ s) (T : Row n) (f : Row n → ℝ) (u : Fin n → ℝ) :
    ∑ i ∈ T, u i * ((s:ℝ)/T.card * link s f T i) =
      avg (layer s T) (fun X => f X * lin u X) := by
  have a : ∀ i ∈ T, u i*((s:ℝ)/T.card*link s f T i) =
      avg (layer s T) (fun X => u i*(f X*atLabel i X)) := by
    intro i hi
    rw [avg_mul_left,site_avg hi hs]
  rw [sum_congr rfl a,← K5M2.avg_sum_fn (layer s T) T (fun i X => u i*(f X*atLabel i X))]
  refine avg_congr fun X hx => ?_
  simp_rw [mul_left_comm (u _) (f X),← mul_sum,sum_label (mem_powersetCard.mp hx).1]

theorem sum_links (hs : 1 ≤ s) (hT : 1 ≤ T.card) (f : Row n → ℝ) (u : Fin n → ℝ) :
    ∑ i ∈ T, u i * link s f T i =
      (T.card:ℝ)/s * avg (layer s T) (fun X => f X * lin u X) := by
  rw [← link_lin hs]
  simp_rw [mul_left_comm (u _) ((s:ℝ)/T.card),← mul_sum,
    ← mul_assoc,div_mul_div_cancel₀ (show (s:ℝ) ≠ 0 by positivity),div_self
      (show (T.card:ℝ) ≠ 0 by positivity),one_mul]

theorem mark_lin (s : ℕ) (M T : Row n) (f : Row n → ℝ) (u : Fin n → ℝ) :
    avg M (fun i => u i * lastCost s i f T) =
      withMark s M T (fun i X => u i*(1-f X)) := by
  simp only [withMark,avg_mul_left,lastCost]
  rfl

theorem hit_lin (hd : Disjoint M T) (hs : 2 ≤ s) (f : Row n → ℝ) (u : Fin n → ℝ) :
    ∑ i ∈ T, u i * hitCost s M f T i =
      withMark s M T (fun j X => (1-f X)*(lin u X-u j)) := by
  unfold hitCost
  rw [link_lin (by omega : 1 ≤ s-1),withMark,avg_swap]
  refine avg_congr fun X hx => ?_
  rw [failed,← avg_mul_right]
  refine avg_congr fun j hj => ?_
  have miss := disjoint_left.mp (hd.mono_right (mem_powersetCard.mp hx).1) hj
  simp only [lin,sum_insert miss,add_sub_cancel_left]

def markedLink (s : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) (i : Fin n) :=
  avg M fun j => link (s-1) (fun X => f (insert j X)) T i

theorem marked_lin (hd : Disjoint M T) (hs : 2 ≤ s) (hT : 1 ≤ T.card) (f : Row n → ℝ)
    (u : Fin n → ℝ) :
    ∑ i ∈ T, u i * markedLink s M f T i =
      (T.card:ℝ)/((s-1:ℕ):ℝ) * withMark s M T (fun j X => f X*(lin u X-u j)) := by
  unfold markedLink withMark
  simp_rw [← avg_mul_left]
  rw [← K5M2.avg_sum_fn M T (fun i j => u i*link (s-1) (fun X => f (insert j X)) T i)]
  refine avg_congr fun j hj => ?_
  rw [sum_links (by omega : 1 ≤ s-1) hT,avg_mul_left]
  congr 1
  refine avg_congr fun X hx => ?_
  have miss := disjoint_left.mp (hd.mono_right (mem_powersetCard.mp hx).1) hj
  simp only [lin,sum_insert miss,add_sub_cancel_left]

end Erdos1020.Slice.Traces
end
end FileMarkLinear

/- Erdos1020General/MarkGrams.lean -/
section FileMarkGrams
/-! The three pointwise budgets yield Gram matrices for arbitrary
lists of test functions. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m t r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {j : Fin n}
  {ι : Type*} [Fintype ι]

def labelGram (S : Row n) (w : Fin n → ℝ) (F : ι → Fin n → ℝ) (a b : ι) :=
  ∑ i ∈ S, w i * (F a i * F b i)

theorem label_gram {S : Row n} {w : Fin n → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (F : ι → Fin n → ℝ) :
    Positive (labelGram S w F) :=
  Positive.sum S (fun i a b => w i * (F a i * F b i))
    (fun i hi => (Positive.outer (fun a => F a i)).smul (hw i hi))

def markRest (m r : ℕ) (T : Row n) (G : Family n) (H : Row n → ℝ) (i : Fin n) :=
  kap n r*(pointCap m r G H-label m r G H i) -
    singleCharge m r (lastCost r i (ind G) T) (lastCost (r-1) i H T) / m

def exteriorRest (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (i : Fin n) :=
  kap n r*(pointCap m r G H-label m r G H i) -
    (offCost m r (link r (ind G) T i) (link (r-1) H T i) +
      singleCharge m r (hitCost r M (ind G) T i) (hitCost (r-1) M H T i))

def linkRest (m t : ℕ) (M T : Row n) (j : Fin n) (G : Family n) (H : Row n → ℝ)
    (sharp : Bool) (i : Fin n) :=
  kap n (t+1:ℕ) * (bills m t M T j G H
    (hitCost (t+1) M (ind G) T i) (hitCost t M H T i) sharp - siteGain m t G H T i)

theorem Frame.mark_gram (p : Frame m r M T) (o : Pair (m+1) r G H)
    {w : Fin n → ℝ} (hw : ∀ i ∈ M, 0 ≤ w i) (F : ι → Fin n → ℝ) :
    Positive (labelGram M (fun i => w i * markRest m r T G H i) F) := by
  refine label_gram (fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr ?_)) F
  have hm := p.hm
  rw [div_le_iff₀ (by positivity)]
  simpa only [markScale,mul_assoc,mul_comm (m:ℝ)] using p.mark_charge o hi

theorem Frame.exterior_gram (p : Frame m r M T) (o : Pair (m+1) r G H)
    (F : ι → Fin n → ℝ) :
    Positive (labelGram T (exteriorRest m r M T G H) F) :=
  label_gram (fun _ hi => sub_nonneg.mpr (p.off_charge o hi)) F

theorem Frame.link_gram (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (sharp : Bool) (F : ι → Fin n → ℝ) :
    Positive (labelGram T (linkRest m t M T j G H sharp) F) := by
  have hr := p.hr
  have kn := kap_pos_nat (by omega : 0 < t+1) (off_size p.hm (by omega) p.ground).2.1
  exact label_gram
    (fun _ hi => mul_nonneg kn.le (sub_nonneg.mpr (p.site_counted o l ls hi sharp))) F

theorem Frame.mark_moment (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
    (u : Fin n → ℝ) :
    ∑ i ∈ M, u i * markRest m r T G H i =
      kap n r * (pointCap m r G H * lin u M - lin (fun i => u i * label m r G H i) M) -
        singleCharge m r
          (withMark r M T (fun i X => u i*(1-ind G X)))
          (withMark (r-1) M T (fun i X => u i*(1-H X))) := by
  rw [← mark_lin,← mark_lin]
  simp only [markRest,singleCharge,lin,avg,p.size]
  have e (i : Fin n) : u i * (kap n r*(pointCap m r G H-label m r G H i) -
      (paidUpper m r * feeTop m r * lastCost r i (ind G) T +
        lowerDebit m r * feeLow m r * lastCost (r-1) i H T) / m) =
      kap n r*(pointCap m r G H*u i - u i*label m r G H i) -
      (paidUpper m r * feeTop m r * (u i*lastCost r i (ind G) T) +
        lowerDebit m r * feeLow m r * (u i*lastCost (r-1) i H T)) / m := by ring
  simp_rw [e,sum_sub_distrib,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum]
  ring

end Erdos1020.Slice.Traces
end
end FileMarkGrams

/- Erdos1020General/MarkOrdered.lean -/
section FileMarkOrdered
/-! Ordered link means give the three covariance bounds on each
exterior slice and the opposite inequality on singleton marks. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s r : ℕ} {M T : Row n} {f : Row n → ℝ} {i j : Fin n}
  {c g : Fin n → ℝ} {a z : ℝ}

theorem ordered_links (h : Ordered.Left T f) (hs : 1 ≤ s) (ht : s ≤ T.card)
    (hi : i ∈ T) (hj : j ∈ T) (e : i < j) : link s f T j ≤ link s f T i := by
  by_cases b : s=1
  · subst s
    simpa [link,avg,layer] using h i hi j hj e ∅ (empty_subset _) (by simp) (by simp)
  have ij := mem_erase.mpr ⟨e.ne,hi⟩
  have ji := mem_erase.mpr ⟨e.ne',hj⟩
  have t : 1 ≤ s-1 := by omega
  rw [link,link,condition ij t,condition ji t,card_erase_of_mem hj,card_erase_of_mem hi,
    erase_right_comm]
  have same : link (s-1) (fun X => f (insert j X)) (T.erase j) i =
      link (s-1) (fun X => f (insert i X)) (T.erase i) j := by
    rw [link,link,erase_right_comm]
    exact avg_congr fun X _ => by rw [insert_comm]
  rw [same]
  apply add_le_add_right
  have q : 0 < T.card-1 := by omega
  have v : ((s-1:ℕ):ℝ)/((T.card-1:ℕ):ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le_sub_right ht 1)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr v)
  refine avg_mono fun X hx => ?_
  have sub := (mem_powersetCard.mp hx).1
  exact h i hi j hj e X ((sub.trans (erase_subset _ _)).trans (erase_subset _ _))
    (fun m => notMem_erase i T (mem_of_mem_erase (sub m))) (fun m => notMem_erase j _ (sub m))

theorem aligned_of_dec (hc : Antitone c)
    (hg : ∀ i ∈ T, ∀ j ∈ T, i < j → g j ≤ g i) : Aligned T c g := by
  intro i hi j hj
  rcases lt_trichotomy i j with ij|rfl|ji
  · exact Or.inr ⟨hc ij.le,hg _ hi _ hj ij⟩
  · exact Or.inl ⟨le_rfl,le_rfl⟩
  exact Or.inl ⟨hc ji.le,hg _ hj _ hi ji⟩

theorem aligned_links (dec : Decreasing f) (hc : Antitone c) (hs : 1 ≤ s) (ht : s ≤ T.card) :
    Aligned T c (link s f T) :=
  aligned_of_dec hc fun _ hi _ hj ij =>
    ordered_links (fun _ _ _ _ h _ _ => dec.compare h) hs ht hi hj ij

theorem aligned_marked (dec : Decreasing f) (hc : Antitone c) (hd : Disjoint M T)
    (hs : 2 ≤ s) (ht : s ≤ T.card) : Aligned T c (markedLink s M f T) := by
  apply aligned_of_dec hc
  intro i hi j hj ij
  refine avg_mono fun v hv => ordered_links ?_ (by omega) (by omega) hi hj ij
  intro x hx y hy xy X _ missX missY
  have xv : x ≠ v := by rintro rfl; exact disjoint_left.mp hd hv hx
  have yv : y ≠ v := by rintro rfl; exact disjoint_left.mp hd hv hy
  dsimp only
  rw [insert_comm v,insert_comm v]
  exact dec.compare xy (by simp [xv,missX]) (by simp [yv,missY])

theorem mark_cov (dec : Decreasing f) (hc : Antitone c) (hd : Disjoint M T)
    (hm : M.Nonempty) (s : ℕ) :
    avg M (fun i => c i * lastCost s i f T) ≤ avg M c * single s M f T := by
  have e : single s M f T = avg M (fun i => lastCost s i f T) := by
    rw [single_mean]
    exact avg_swap _ _ (fun X i => 1-f (insert i X))
  have al : Aligned M c (fun i => -lastCost s i f T) := by
    apply aligned_of_dec hc
    intro i hi j hj ij
    refine neg_le_neg (avg_mono fun X hx => sub_le_sub_left ?_ 1)
    have off := hd.mono_right (mem_powersetCard.mp hx).1
    exact dec.compare ij (disjoint_left.mp off hi) (disjoint_left.mp off hj)
  have q := al.positive hm
  simp only [pairCov,mul_neg,mean_neg] at q
  rw [e]
  linarith only [q]

theorem link_moments (dec : Decreasing f) (hc : Antitone c) (hd : Disjoint M T)
    (hs : 2 ≤ s) (ht : s ≤ T.card) (lo : ∀ i ∈ T, a ≤ c i) (cap : ∀ i ∈ T, c i ≤ z) :
    OrderedMoments T c (link s f T) a z ∧ OrderedMoments T c (markedLink s M f T) a z := by
  have ne := card_pos.mp (show 0 < T.card by omega)
  exact ⟨(aligned_links dec hc (by omega) ht).moments ne lo cap,
    (aligned_marked dec hc hd hs ht).moments ne lo cap⟩

end Erdos1020.Slice.Traces
end
end FileMarkOrdered

/- Erdos1020General/MarkRange.lean -/
section FileMarkRange
/-! Uniform endpoints over a closed interval of excess values. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {a b e : ℝ}

def siteSlope (n m r : ℕ) :=
  (upWeight m r+lowWeight m r*(1/(r:ℝ)))*upWeight (m+1) r*siteScale n r

def negCap (n m r : ℕ) (b : ℝ) :=
  inflation n r*(upWeight m r+
    (lowWeight m r-lowWeight (m+1) r-siteSlope n m r)*(1-b))/lowWeight (m+1) r

def posCap (n m r : ℕ) (a b : ℝ) :=
  inflation n r*(1-upWeight m r-(lowWeight m r-lowWeight (m+1) r)*(1-b))/lowWeight (m+1) r -
    inflation n r*lowWeight m r*(1/(r:ℝ))*(1-upWeight (m+1) r*(1-a))*siteScale n r /
      lowWeight (m+1) r

theorem weight_change (hm : 2 ≤ m) (hr : 2 ≤ r) :
    0 ≤ lowWeight m r-lowWeight (m+1) r :=
  le_trans (by positivity) (Weights.delta hm hr)

theorem weight_half (hm : 2 ≤ m) (hr : 2 ≤ r) : lowWeight m r ≤ 1/2 := by
  induction m,hm using Nat.le_induction with
  | base => exact (Weights.two_eq hr).le
  | succ k h ih => exact (sub_nonneg.mp (weight_change h hr)).trans ih

theorem slope_lower (hm : 2 ≤ m) (hr : 2 ≤ r) (hn : r ≤ n) :
    lowWeight m r-lowWeight (m+1) r ≤ siteSlope n m r := by
  have b : 2 ≤ m+1 := by omega
  have h : 1 ≤ siteScale n r := by
    rw [siteScale,le_div_iff₀ (extensions_pos hn),one_mul,extensions]
    linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  have u : 1/2 ≤ upWeight m r+lowWeight m r*(1/(r:ℝ)) := by
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (low_pos hm hr).le (by positivity))
    rw [upWeight]
    linarith only [weight_half hm hr]
  have v : 1/2 ≤ upWeight (m+1) r := by
    rw [upWeight]
    linarith only [weight_half b hr]
  have p := mul_le_mul u v (by norm_num) (le_trans (by norm_num) u)
  have f := mul_le_mul p h zero_le_one (le_trans (by norm_num) p)
  unfold siteSlope
  linarith only [f,weight_half hm hr,Weights.third b hr]

theorem neg_increasing (hm : 2 ≤ m) (hr : 2 ≤ r) (hn : r < n) (le : e ≤ b) :
    negCap n m r e ≤ negCap n m r b := by
  have h := slope_lower hm hr hn.le
  unfold negCap
  apply div_le_div_of_nonneg_right _ (low_pos (by omega) hr).le
  apply mul_le_mul_of_nonneg_left _ (inflation_pos (by omega) hn).le
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr le)]

theorem pos_increasing (hm : 2 ≤ m) (hr : 2 ≤ r) (hn : r < n) (lo : a ≤ e) (hi : e ≤ b) :
    posCap n m r e e ≤ posCap n m r a b := by
  have u := up_pos (by omega : 2 ≤ m+1) hr
  have v := low_pos (by omega : 2 ≤ m+1) hr
  have z := (inflation_pos (by omega) hn).le
  have t := (low_pos hm hr).le
  have p : 0 ≤ siteScale n r := div_nonneg (Nat.cast_nonneg _) (extensions_pos hn.le).le
  unfold posCap
  refine sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ z) v.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) p) v.le)
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hi _) (weight_change hm hr)) _
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left lo _) u.le) _

theorem Frame.region_caps (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (lo : a ≤ excess r G H) (hi : excess r G H ≤ b) (i : Fin n) :
    -negCap n m r b ≤ label m r G H i ∧ label m r G H i ≤ pointCap m r G H ∧
    pointCap m r G H ≤ posCap n m r a b := by
  have hr := p.hr
  have v : 2 ≤ r := by omega
  have hn := (off_size p.hm v p.ground).2.1
  have e := o.point_caps p.hm v p.ground i
  dsimp only at e
  refine ⟨le_trans (neg_le_neg (neg_increasing p.hm v hn hi)) (le_trans (le_of_eq ?_) e.1),
    e.2,le_trans (le_of_eq ?_) (pos_increasing p.hm v hn lo hi)⟩
  · rw [o.test_average hn.le,o.densities.2,negCap,siteSlope]
    ring
  rw [pointCap,o.test_average hn.le,o.densities.2,posCap]
  ring

end Erdos1020.Slice.Traces
end
end FileMarkRange

/- Erdos1020General/MarkMeans.lean -/
section FileMarkMeans
/-! The two means and the positions of the separating coefficients.
Both the last mark and the first exterior point can be used as a cut. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {i j : Fin n}
  {c : Fin n → ℝ} {z C : ℝ}

def ratio (m r : ℕ) := (1/(r:ℝ))/((1+xParam m)*(1-1/(r:ℝ)))

def Separates (M T : Row n) (c : Fin n → ℝ) (z : ℝ) :=
  (∀ i ∈ M, z ≤ c i) ∧ (∀ j ∈ T, c j ≤ z)

structure First (T : Row n) (i : Fin n) : Prop where
  mem : i ∈ T
  below : ∀ j ∈ T, i ≤ j

theorem Frame.nonempty (p : Frame m r M T) : M.Nonempty ∧ T.Nonempty := by
  have a := p.hm
  have b := p.hr
  have h := p.room
  exact ⟨card_pos.mp (by rw [p.size]; omega),card_pos.mp (by omega)⟩

theorem Frame.first (p : Frame m r M T) : ∃ i, First T i :=
  ⟨T.min' p.nonempty.2,min'_mem T _,fun _ hj => min'_le T _ hj⟩

theorem Frame.last (p : Frame m r M T) : ∃ i, Last M i :=
  has_last (card_pos.mpr p.nonempty.1)

theorem Frame.ordered (p : Frame m r M T) (o : Pair (m+1) r G H) :
    Antitone (label m r G H) := by
  have h := p.hr
  have a := p.hm
  have b : 2 ≤ r := by omega
  exact o.ordered b (off_size a b p.ground).2.1 (up_nonneg a b) (low_pos a b).le
    (low_pos (by omega) b).le

theorem Frame.at_last (p : Frame m r M T) (hc : Antitone c) (l : Last M i) :
    Separates M T c (c i) :=
  ⟨fun _ h => hc (l.top _ h),fun _ h => hc (p.order _ l.mem _ h).le⟩

theorem Frame.at_first (p : Frame m r M T) (hc : Antitone c) (b : First T i) :
    Separates M T c (c i) :=
  ⟨fun _ h => hc (p.order _ h _ b.mem).le,fun _ h => hc (b.below _ h)⟩

theorem Frame.ratio_eq (p : Frame m r M T) : ratio m r = (m:ℝ)/T.card := by
  have hr := p.hr
  have hm := p.hm
  have z : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [ratio,xParam,p.pop,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ r by omega),
    Nat.cast_one,show 1-1/(r:ℝ) = ((r:ℝ)-1)/r by field_simp]
  field_simp

theorem Frame.ratio_bounds (p : Frame m r M T) : 0 < ratio m r ∧ ratio m r ≤ 1 := by
  have hm := p.hm
  have ht := card_pos.mpr p.nonempty.2
  have v : m ≤ T.card := by
    have r0 := p.hr
    rw [p.pop]
    simpa using Nat.mul_le_mul (Nat.le_succ m) (show 1 ≤ r-1 by omega)
  rw [p.ratio_eq]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast v)⟩

theorem Frame.mean_balance (p : Frame m r M T) (hc : ∑ i, c i = 0) :
    avg T c = -ratio m r * avg M c := by
  have h : ∑ i ∈ T, c i = -∑ i ∈ M, c i := by
    rw [eq_neg_iff_add_eq_zero,add_comm,← sum_union p.order.disjoint,p.all,hc]
  rw [p.ratio_eq,avg,h,K5M2.sum_eq_card_mul_avg,p.size]
  ring

theorem Frame.cut_bounds (p : Frame m r M T) (hc : ∑ i, c i = 0) (sep : Separates M T c z)
    (cap : ∀ i ∈ M, c i ≤ C) :
    0 ≤ avg M c ∧ -ratio m r*C ≤ -ratio m r*avg M c ∧
      -ratio m r*avg M c ≤ z ∧ z ≤ avg M c ∧ avg M c ≤ C := by
  have a : avg M c ≤ C :=
    (avg_mono (g := fun _ => C) cap).trans_eq (avg_const p.nonempty.1 C)
  have b : z ≤ avg M c :=
    (avg_const p.nonempty.1 z).symm.trans_le (avg_mono sep.1)
  have d : -ratio m r*avg M c ≤ z := by
    rw [← p.mean_balance hc]
    exact (avg_mono (g := fun _ => z) sep.2).trans_eq (avg_const p.nonempty.2 z)
  have q := p.ratio_bounds.1
  refine ⟨?_,mul_le_mul_of_nonpos_left a (neg_nonpos.mpr q.le),d,b,a⟩
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1+ratio m r by positivity)
  linarith only [b,d]

theorem Frame.cut_links (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (b : First T j) {v : ℝ} (hi : excess r G H ≤ v) :
    OrderedMoments T (label m r G H) (link r (ind G) T)
      (-negCap n m r v) (label m r G H j) ∧
    OrderedMoments T (label m r G H) (markedLink r M (ind G) T)
      (-negCap n m r v) (label m r G H j) := by
  have h := p.room
  have hr := p.hr
  exact link_moments (decreasing_ind o.shifted) (p.ordered o.toPair) p.order.disjoint
    (by omega) (by omega) (fun i _ => (p.region_caps o le_rfl hi i).1)
    (p.at_first (p.ordered o.toPair) b).2

theorem Frame.lower_cut_links (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (b : First T j) {v : ℝ} (hi : excess r G H ≤ v) :
    OrderedMoments T (label m r G H) (link (r-1) H T)
      (-negCap n m r v) (label m r G H j) ∧
    OrderedMoments T (label m r G H) (markedLink (r-1) M H T)
      (-negCap n m r v) (label m r G H j) := by
  have h := p.room
  have hr := p.hr
  exact link_moments o.dec (p.ordered o.toPair) p.order.disjoint
    (by omega) (by omega) (fun i _ => (p.region_caps o le_rfl hi i).1)
    (p.at_first (p.ordered o.toPair) b).2

end Erdos1020.Slice.Traces
end
end FileMarkMeans

/- Erdos1020General/MarkPowers.lean -/
section FileMarkPowers
/-! Label powers, centered powers, and support constraints. The mass
is kept explicit so that exponent zero can use a separate scaling. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {S M T : Row n} {c : Fin n → ℝ} {a z w : ℝ} {ι : Type*} [Fintype ι]

def powMass (w : ℝ) (S : Row n) (c : Fin n → ℝ) (d : ℕ) :=
  w * ∑ i ∈ S, c i ^ d

def moved (c : Fin n → ℝ) (b : ℝ) (i : Fin n) := c i - b

theorem mass_zero (w : ℝ) (S : Row n) (c : Fin n → ℝ) :
    powMass w S c 0 = w*S.card := by simp [powMass]

theorem mass_one (w : ℝ) (S : Row n) (c : Fin n → ℝ) :
    powMass w S c 1 = w*S.card*avg S c := by
  simp only [powMass,pow_one,K5M2.sum_eq_card_mul_avg,mul_assoc]

theorem pow_join (p : Frame m r M T) (w : ℝ) (c : Fin n → ℝ) (d : ℕ) :
    powMass w univ c d = powMass w M c d + powMass w T c d := by
  rw [powMass,← p.all,sum_union p.order.disjoint,mul_add]
  rfl

theorem pow_gram (hw : 0 ≤ w) (S : Row n) (c : Fin n → ℝ) (d : ι → ℕ) :
    Positive (fun i j => powMass w S c (d i+d j)) := by
  have h := label_gram (S := S) (w := fun _ => w) (fun _ _ => hw) (fun i x => c x ^ d i)
  unfold labelGram at h
  simpa only [powMass,pow_add,← mul_sum] using h

theorem pow_interval (hw : 0 ≤ w) (lo : ∀ i ∈ S, a ≤ c i) (hi : ∀ i ∈ S, c i ≤ z)
    (d : ι → ℕ) :
    Positive (fun i j => (z+a)*powMass w S c (d i+d j+1) -
      powMass w S c (d i+d j+2) - z*a*powMass w S c (d i+d j)) := by
  have h := label_gram (S := S) (w := fun x => w*((c x-a)*(z-c x)))
    (fun x hx => mul_nonneg hw (mul_nonneg (sub_nonneg.mpr (lo _ hx))
      (sub_nonneg.mpr (hi _ hx)))) (fun i x => c x ^ d i)
  refine Eq.mp (congrArg Positive ?_) h
  ext i j
  unfold labelGram powMass
  simp only [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by simp only [pow_add]; ring

theorem pow_endpoints (hw : 0 ≤ w) (lo : ∀ i ∈ S, a ≤ c i) (hi : ∀ i ∈ S, c i ≤ z)
    (d : ι → ℕ) :
    Positive (fun i j => z*powMass w S c (d i+d j) - powMass w S c (d i+d j+1)) ∧
    Positive (fun i j => powMass w S c (d i+d j+1) - a*powMass w S c (d i+d j)) := by
  have h := label_gram (S := S) (w := fun x => w*(z-c x))
    (fun x hx => mul_nonneg hw (sub_nonneg.mpr (hi _ hx))) (fun i x => c x ^ d i)
  have g := label_gram (S := S) (w := fun x => w*(c x-a))
    (fun x hx => mul_nonneg hw (sub_nonneg.mpr (lo _ hx))) (fun i x => c x ^ d i)
  refine ⟨Eq.mp (congrArg Positive ?_) h,Eq.mp (congrArg Positive ?_) g⟩ <;>
    ext i j <;> unfold labelGram powMass <;> simp only [mul_sum,← sum_sub_distrib] <;>
    exact sum_congr rfl fun x _ => by simp only [pow_add]; ring

theorem moved_two (w : ℝ) (S : Row n) (c : Fin n → ℝ) (b : ℝ) :
    powMass w S (moved c b) 2 =
      powMass w S c 2 - 2*b*powMass w S c 1 + w*S.card*b^2 := by
  simp only [powMass,moved,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    _root_.pow_one,mul_right_comm (2:ℝ) _ b,← mul_sum]
  ring

theorem centered_two (w : ℝ) (S : Row n) (c : Fin n → ℝ) :
    powMass w S (moved c (avg S c)) 2 = powMass w S c 2 - w*S.card*(avg S c)^2 := by
  rw [moved_two,mass_one]
  ring

theorem centered_three (w : ℝ) (S : Row n) (c : Fin n → ℝ) :
    let b := avg S c
    powMass w S (moved c b) 3 =
      powMass w S c 3 - 3*b*powMass w S c 2 + 2*b^2*powMass w S c 1 := by
  have e (i) : moved c (avg S c) i ^ 3 =
      c i^3 - 3*avg S c*c i^2 + 3*(avg S c)^2*c i - (avg S c)^3 := by unfold moved; ring
  dsimp only
  simp only [powMass,e,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    _root_.pow_one,← mul_sum]
  rw [K5M2.sum_eq_card_mul_avg S c]
  ring

theorem centered_four (w : ℝ) (S : Row n) (c : Fin n → ℝ) :
    let b := avg S c
    powMass w S (moved c b) 4 = powMass w S c 4 - 4*b*powMass w S c 3 +
      6*b^2*powMass w S c 2 - 3*b^3*powMass w S c 1 := by
  have e (i) : moved c (avg S c) i ^ 4 =
      c i^4 - 4*avg S c*c i^3 + 6*(avg S c)^2*c i^2 - 4*(avg S c)^3*c i +
      (avg S c)^4 := by unfold moved; ring
  dsimp only
  simp only [powMass,e,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    _root_.pow_one,← mul_sum]
  rw [K5M2.sum_eq_card_mul_avg S c]
  ring

end Erdos1020.Slice.Traces
end
end FileMarkPowers
