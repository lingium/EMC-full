module

public import Vendor.Erdos1020General.Group20MomentBill
public import Vendor.Erdos1020General.MarkCubic

@[expose] public section

/-!
The parameter order is that of the two-layer induction. The centre count is s,
the uniformity is k, and a forbidden matching has size s+1.
The combinatorial and spectral inputs are from Hjulskov, see Vendor/README.md.
-/
open Finset EMC Erdos1020 Erdos1020.Slice Erdos1020.Slice.Traces
open Erdos1020.Slice.Traces.Moments
noncomputable section
namespace EMCProof
variable {s k n : ℕ} {G : Family n} {H : Row n → ℝ}

def extFloor (s k : ℕ) : ℝ :=
  if s ≤ 3 then 1/30 else if k ≤ 4 then 1/25 else 1/20

structure Candidate (s k : ℕ) (G : Family n) (H : Row n → ℝ) : Prop where
  centres : 2 ≤ s
  rank : 3 ≤ k
  population : n = (s+1)*k-1
  previous : Previous s k
  obstruction : Obstruction (s+1) k G H
  window : Window (s+1) k (coordinates (s+1) k G H)
  short : 33/125 ≤ mean (k-1) H
  linear : 3/400*xParam s + 11/100*excess k G H ≤ lowWeight (s+1) k ^ 2 * energy s k G H
  outside : extFloor s k < mass s k G H (ext n (s+1))

theorem candidate (hs : 2 ≤ s) (hk : 3 ≤ k) (pop : n = (s+1)*k-1) (prev : Previous s k)
    (h : Obstruction (s+1) k G H) : Candidate s k G H := by
  have win := in_window hs hk pop h prev
  rcases hs.eq_or_lt with rfl | hi
  · obtain ⟨_,_,lo,_,_,e⟩ := Ordered.density_energy h hk pop
    refine ⟨le_rfl,hk,pop,prev,h,win,lo,?_,(three_exterior hk pop h).2⟩
    norm_num [xParam] at e ⊢
    exact e
  · refine ⟨by omega,hk,pop,prev,h,win,(h.clique_gap hi hk pop prev.rows).1.le,
        h.coarse hi hk pop prev.rows,?_⟩
    apply lt_of_eq_of_lt _ (exterior_floors hi hk pop h prev.smaller).2
    unfold wFloor extFloor
    split_ifs <;> norm_num <;> omega

theorem singleRank (hs : 1 ≤ s) : EMCStatement 1 (s+1) := emc_rank_one (by omega)

theorem graphRank (hs : 1 ≤ s) : EMCStatement 2 (s+1) :=
  twinEndBridge (by omega) (by omega) (ls_graph _ (by omega))

theorem intersecting (hk : 2 ≤ k) : EMCStatement k 2 :=
  twinEndBridge (by decide) (by omega) (LS3Hall.ls_two k (by omega))

end EMCProof
