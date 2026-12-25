module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Bounds.Defs
import EMCProof.AllSizes
import EMCProof.Finite
import EMCProof.Range.Unbounded

open Finset EMCProof

private theorem rectangles : AllRectangles :=
  fun _ _ => Jet.complete (fun _ _ => centre) Jet.Cover.allX Jet.Cover.allY Jet.Cover.Corner

public theorem EMC.erdosMatching (n k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    IsGreatest
      {m : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ A ∈ F, A.card = k) ∧
        (¬ ∃ M ⊆ F, M.card = t ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint) ∧
        F.card = m}
      (if n < k * t then n.choose k else
        max ((k * t - 1).choose k) (n.choose k - (n - t + 1).choose k)) := by
  rw [← rectangles.allSizes n k t hk ht]
  let : DecidablePred (fun F : Finset (Finset (Fin n)) => ¬ F.HasHypergraphMatching t) :=
    fun _ => Classical.propDecidable _
  let families := ((univ : Finset (Fin n)).powersetCard k).powerset.filter
    (fun F => ¬ F.HasHypergraphMatching t)
  have mem (F : Finset (Finset (Fin n))) :
      F ∈ families ↔ (∀ A ∈ F, A.card = k) ∧ ¬ F.HasHypergraphMatching t := by
    simp [families, Finset.subset_iff]
  have nonempty : families.Nonempty := by
    refine ⟨∅, (mem ∅).mpr ⟨by simp, ?_⟩⟩
    rintro ⟨M, sub, size, _⟩
    rw [subset_empty.mp sub, card_empty] at size
    omega
  constructor
  · obtain ⟨F, hF, eq⟩ := families.exists_mem_eq_sup nonempty Finset.card
    exact ⟨F, ((mem F).mp hF).1, ((mem F).mp hF).2, eq.symm⟩
  · rintro m ⟨F, uniform, free, rfl⟩
    exact Finset.le_sup (f := Finset.card) ((mem F).mpr ⟨uniform, free⟩)

#print axioms EMC.erdosMatching
