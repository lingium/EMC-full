module

public import EMCProof.Statements

@[expose] public section

open Finset Erdos1020

namespace EMCProof

theorem single_max (n k : ℕ) : f n k 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  let : DecidablePred (fun F : Family n => ¬ F.HasHypergraphMatching 1) :=
    fun _ => Classical.propDecidable _
  unfold f Hypergraph.extremalNumber
  refine Finset.sup_le_iff.mpr fun F h => ?_
  rw [mem_filter] at h
  rw [single h.2,card_empty]

theorem single_extreme {k : ℕ} (hk : 1 ≤ k) : EMCStatement k 1 := by
  intro n hn
  rw [single_max,emcBound,Nat.mul_one,Nat.choose_eq_zero_of_lt (by omega)]
  cases n with
  | zero => rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k)];simp
  | succ n => simp

theorem AllRectangles.full (h : AllRectangles) {k t : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) : EMCStatement k t := by
  rcases ht.eq_or_lt with rfl | a
  · exact single_extreme hk
  exact h.extreme hk (by omega)

theorem AllRectangles.allSizes (h : AllRectangles) (n k t : ℕ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) :
    f n k t = if n < k*t then n.choose k else
      max ((k*t-1).choose k) (n.choose k-(n-t+1).choose k) := by
  split
  · exact f_of_lt_kr (by rwa [Nat.mul_comm])
  exact h.full hk ht n (by omega)
end EMCProof
