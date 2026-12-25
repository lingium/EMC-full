module

public import EMCProof.Reduction
public import EMCProof.Order

@[expose] public section

/-! Apply the order identity to actual shifted pairs on the equality line. -/
open Finset EMC Erdos1020 Erdos1020.Slice Erdos1020.Slice.Traces
noncomputable section
namespace EMCProof
variable {n s k : ℕ} {G : Family n} {H : Row n → ℝ}
  {C V : Row n} {z : Fin n → ℝ}

theorem balance (f : Frame s k C V) (L : ℝ) :
    (C.card:ℝ) * L = (V.card:ℝ) * (Traces.ratio s k * L) := by
  have h : (V.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr f.nonempty.2).ne'
  rw [f.size, f.ratio_eq, ← mul_assoc, mul_div_cancel₀ _ h]

theorem order_real (f : Frame s k C V) (hz : ∑ i, z i = 0)
    (ho : Antitone z) (p L : ℝ) (hL : ∀ i ∈ C, z i ≤ L) :
    let b := Traces.ratio s k * L
    let U := L+b
    let t := fun i => z i+b
    let Q := p * ∑ i, z i^2
    let R := Q - U * (p * ∑ i ∈ C, z i)
    R^2 + (p * s * L * U - Q) * Order.square V p t ≤
      Order.loss C p U t * Order.cubic C V p U t := by
  intro b U t Q R
  have hsum : (∑ i ∈ C, z i) + ∑ j ∈ V, z j = 0 := by
    rw [← sum_union f.order.disjoint, f.all, hz]
  have eq : Order.q2 C V p z = Q := by
    unfold Order.q2 Q
    rw [← sum_union f.order.disjoint, f.all]
  have bal : (C.card:ℝ) * (U-b) = (V.card:ℝ)*b := by
    unfold U
    rw [add_sub_cancel_right]
    exact balance f L
  have v : Order.square V p t - Order.cross C p U t = R := by
    rw [show R = Order.q2 C V p z - U*(p * ∑ i ∈ C, z i) from by rw [eq]]
    exact Order.shift C V p U z b hsum bal
  have a : Order.loss C p U t = p * ((s:ℝ)*L - ∑ i ∈ C, z i) := by
    unfold Order.loss
    have e : ∀ i, U - t i = L-z i := by intro i; unfold U t; ring
    simp only [e, sum_sub_distrib, sum_const, nsmul_eq_mul, f.size]
  have hi : ∀ i ∈ C, t i ≤ U := fun i hi => add_le_add_left (hL i hi) b
  have hlo : ∀ i ∈ C, ∀ j ∈ V, t j ≤ t i := by
    intro i hi j hj
    exact add_le_add_left (ho (f.order i hi j hj).le) b
  have h := Order.rearrangement C V p U t hi hlo
  rw [v] at h
  have h' : U*Order.loss C p U t - R = p * s * L * U - Q := by
    rw [a]
    unfold R
    ring
  rwa [h'] at h

def debit (s k : ℕ) : ℝ := min (paidUpper s k) (lowerDebit s k)

theorem debit_positive (hs : 2 ≤ s) (hk : 2 ≤ k) : 0 < debit s k := by
  obtain ⟨_,b,c⟩ := debit_pos hs hk
  exact lt_min c b

theorem mark_loss (f : Frame s k C V) (o : OnLine (s+1) k G H) :
    debit s k * mass s k G H V ≤
      markScale n s k * (pointCap s k G H - markMean s k C G H) := by
  have hs := f.hm
  have hk := f.hr
  have ⟨_,hL,hU⟩ := debit_pos hs (show 2 ≤ k by omega)
  have ht : 0 ≤ lossTop s k V G H := by
    rw [(f.pay o).1]
    exact mul_nonneg (price_pos (by omega) (by omega)).le (loss_nn (ind_range G) C V k _)
  have hb : 0 ≤ lossLow s k V G H := by
    rw [(f.pay o).2]
    exact loss_nn o.range C V (k-1) _
  have lo := f.fees o
  apply le_trans _ (f.sum_loss o).1
  rw [← f.spent G H, mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ht).trans
      (mul_le_mul_of_nonneg_left (by linarith only [lo.1]) hU.le)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hb).trans
      (mul_le_mul_of_nonneg_left (by linarith only [lo.2]) hL.le)

theorem Candidate.mark_gap (h : Candidate s k G H) :
    debit s k * extFloor s k <
      markScale n s k * (pointCap s k G H - markMean s k (marks n s) G H) := by
  have p := initial h.centres h.rank h.population
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h.outside
    (debit_positive h.centres (le_trans (by decide : 2 ≤ 3) h.rank)))
    (mark_loss p h.obstruction.toOnLine)

theorem Candidate.cubic (h : Candidate s k G H) :
    let L := pointCap s k G H
    let b := Traces.ratio s k * L
    let U := L+b
    let c := label s k G H
    let t := fun i => c i + b
    let Q := variance k c
    let R := Q - U * (kap n k * ∑ i ∈ marks n s, c i)
    R^2 + (kap n k * s * L * U - Q) * Order.square (ext n (s+1)) (kap n k) t ≤
      Order.loss (marks n s) (kap n k) U t *
        Order.cubic (marks n s) (ext n (s+1)) (kap n k) U t := by
  have p := initial h.centres h.rank h.population
  exact order_real p (label_zero _ _ _ _) (p.ordered h.obstruction.toPair)
    (kap n k) (pointCap s k G H)
    (fun i _ => (p.region_caps h.obstruction.toOnLine le_rfl le_rfl i).2.1)

end EMCProof
