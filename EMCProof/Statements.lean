module

public import EMCProof.Layers

@[expose] public section

/-!
Translate the two-layer induction to the ordinary matching bound.
Here k is the cardinality of a member and t is the forbidden matching size.
-/
open Finset Erdos1020
namespace EMCProof
variable {n k t : ℕ}

def AllRectangles := ∀ s k : ℕ, Rectangle s k

theorem single {F : Finset (Finset (Fin n))} (h : ¬ F.HasHypergraphMatching 1) :
    F = ∅ := by
  by_contra ne
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr ne
  apply h
  refine ⟨{a},singleton_subset_iff.mpr ha,card_singleton _,?_⟩
  intro b hb c hc neq
  have i : b = a := mem_singleton.mp hb
  have j : c = a := mem_singleton.mp hc
  exact (neq (i.trans j.symm)).elim

theorem AllRectangles.bound (h : AllRectangles)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : k*t ≤ n)
    (F : Finset (Finset (Fin n))) (uniform : ∀ A ∈ F, A.card = k)
    (free : ¬ F.HasHypergraphMatching t) :
    F.card ≤ max ((k*t-1).choose k) (n.choose k - (n-t+1).choose k) := by
  rcases ht.eq_or_lt with rfl|hi
  · rw [single free, card_empty]
    exact Nat.zero_le _
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have u : s+1 ≤ n := (Nat.le_mul_of_pos_left _ hk).trans hn
  rw [Nat.mul_comm] at hn
  rw [Nat.mul_comm k,show n-(s+1)+1 = n-s by omega]
  exact (h s k).family hk (by omega) hn uniform free

theorem AllRectangles.extreme (h : AllRectangles) (hk : 1 ≤ k)
    (ht : 2 ≤ t) : EMCStatement k t := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  exact (h s k).emc hk (by omega)

theorem AllRectangles.sizes (h : AllRectangles) (n k t : ℕ) (hk : 1 ≤ k) (ht : 2 ≤ t) :
    f n k t = if n < k*t then n.choose k else
      max ((k*t-1).choose k) (n.choose k-(n-t+1).choose k) := by
  split
  · exact f_of_lt_kr (by rwa [Nat.mul_comm])
  exact h.extreme hk ht n (by omega)

end EMCProof
