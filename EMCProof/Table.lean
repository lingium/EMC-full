module

public import Vendor.Erdos1020General.CodeArray
public import EMCProof.Sparse

@[expose] public section

/-!
A counterexample is mapped to a bounded vector with feasible signed rows.
The expressions on the sparse side refer to scalar parameters and finite words.
-/
open Finset EMC Erdos1020 Erdos1020.Slice Erdos1020.Slice.Traces
open Erdos1020.Slice.Traces.Moments Erdos1020.Domains
open Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Slice.Certificate
namespace EMCProof

noncomputable section

def Required (s k : ℕ) : Prop := 2 ≤ s ∧ 3 ≤ k ∧ (s ≠ 2 ∨ k ≠ 3)

structure BoundedRows (s k : ℕ) (z : Region) (v : Fin (width z) → ℝ) : Prop where
  one : v (constIdx z) = 1
  floor : Floor (s+1) k z ≤ v (varIdx z)
  cap : ∀ j, |v j| ≤ majorant (s+1) k z j
  laws : Certificate.Feasible 6 (shapes (s+1) z) (Certificate.scores (Code.coefficients s k z) v)

def cells (s : ℕ) (z : Region) (f : Key → ℝ) (i : Fin (width z)) :=
  Code.coordinate s z f i.val

namespace Sparse
variable {s k : ℕ} {z : Region} {f : Key → ℝ}

theorem terms_evaluated {t : Scalar → ℝ} {ls : List Row} {vs : List ℝ}
    (h : List.Forall₂ (Represents t f) (ls.map some) vs) :
    ls.map (evaluate t f) = vs := by
  induction ls generalizing vs with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases h with
    | cons head tail => rw [List.map_cons,head x rfl,ih tail]

def coefficientsAt (s k : ℕ) (z : Region) := Code.numeric (Wire.source s k) (Wire.area s k) z

theorem represents_table {ls : List Row} (ht : table s k z = ls.map some) (v : Key → ℝ) :
    ls.map (evaluate (coefficientsAt s k z) v) = program s k z v := by
  apply terms_evaluated
  rw [← ht]
  exact rows s k z v

theorem aligns (hs : 2 ≤ s) (hk : 3 ≤ k) {ls : List Row} (ht : table s k z = ls.map some)
    (v : Key → ℝ) :
    Align (readAt (scores (Code.coefficients s k z) (cells s z v))) 0
      (ls.map (evaluate (coefficientsAt s k z) v)) := by
  rw [represents_table ht]
  exact Code.exact_rows hs hk z v

theorem aligned_sum (b : ℕ → ℝ) (u : ℕ → ℝ) (ls : List ℝ) (o : ℕ) (a : Align u o ls) :
    ((ls.zipIdx o).map fun p => b p.2 * p.1).sum =
      ∑ i ∈ range ls.length, b (o+i)*u (o+i) := by
  induction ls generalizing o with
  | nil => simp
  | cons l ls ih =>
    have h : u o = l := by simpa using a 0 l (by simp)
    have t : Align u (o+1) ls := by
      intro i x e
      rw [add_assoc, add_comm 1]
      exact a (i+1) x e
    rw [List.zipIdx_cons,List.map_cons,List.sum_cons,ih _ t,List.length_cons, sum_range_succ']
    simp only [add_zero,h,add_assoc,add_comm 1]
    exact add_comm _ _

theorem valid (hs : 2 ≤ s) (hk : 3 ≤ k) {ls : List Row} (ht : table s k z = ls.map some)
    (hv : BoundedRows s k z (cells s z f))
    (w : Fin (height (s+1) z) → ℝ) (hw : Factored (readAt w) 6 (shapes (s+1) z)) :
    0 ≤ ((ls.zipIdx.map fun q =>
      readAt w q.2 * evaluate (coefficientsAt s k z) f q.1).sum) := by
  have align := aligns hs hk ht f
  have positive := factor_value (Moments.rows (s+1) z) hv.laws hw
  have size : ls.length = height (s+1) z := by
    have e := congrArg List.length (represents_table ht f)
    rw [List.length_map] at e
    rw [e]
    rw [← Code.archive_eval s k z f,List.length_map,Code.archive_length hs hk]
  have u := aligned_sum (readAt w) _ _ _ align
  rw [List.length_map,size] at u
  simp only [List.zipIdx_map,List.map_map,Function.comp_def,Prod.map,id,zero_add] at u
  rw [← score_eq] at u
  exact positive.nonneg.trans_eq u.symm
end Sparse

end
end EMCProof
