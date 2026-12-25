module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Bounds.Defs

public section

/-- The Erdős matching conjecture. Among all families of k-subsets of an n-element set
with no t pairwise disjoint members, the stated maximum is attained. -/
theorem EMC.erdosMatching (n k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    IsGreatest
      {m : ℕ | ∃ F : Finset (Finset (Fin n)),
        (∀ A ∈ F, A.card = k) ∧
        (¬ ∃ M ⊆ F, M.card = t ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint) ∧
        F.card = m}
      (if n < k * t then n.choose k else
        max ((k * t - 1).choose k) (n.choose k - (n - t + 1).choose k)) := by
  sorry
