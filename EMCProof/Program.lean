module

public import EMCProof.Table
public import EMCProof.LiteralEqRows
public import EMCProof.LiteralBaseRows
public import EMCProof.LiteralTraceRows
public import EMCProof.LiteralBaseData
public import EMCProof.LiteralTraceData

@[expose] public section

/-! A single sparse array of symbolic coefficients, shared between all parameter pairs. -/
open Finset Erdos1020 Erdos1020.Slice Erdos1020.Slice.Traces
open Erdos1020.Slice.Traces.Moments Erdos1020.Domains
open Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Slice.Certificate

namespace EMCProof.Sparse

def limits (s k : ℕ) (z : Region) :=
  (Tape.supplement ops (col (s+1) z) s k z).map fun t => t.getD []

theorem limits_eq (s k : ℕ) (z : Region) :
    (limits s k z).map some = Tape.supplement ops (col (s+1) z) s k z := by
  unfold limits Tape.supplement
  split
  · rfl
  generalize priority (marked z) = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,ih]
    rfl

noncomputable def plan (s k : ℕ) (z : Region) :=
  expandedEqRows ++ expandedBaseRows ++
  (if marked z then expandedTraceRows else []) ++ limits s k z ++
  expandedBaseData ++ (if marked z then expandedTraceData else [])

theorem exact_table (s k : ℕ) (z : Region) :
    table s k z = (plan s k z).map some := by
  simp only [table,Tape.matrix,plan,List.map_append,eqRows_collected,baseRows_collected,
    traceRows_collected,baseData_collected,traceData_collected,limits_eq]
  split <;> rfl

variable {s k : ℕ} {z : Region} {f : Key → ℝ}

theorem weighted (hs : 2 ≤ s) (hk : 3 ≤ k) (hv : BoundedRows s k z (cells s z f))
    (w : ℕ → ℝ) (hw : Factored w 6 (shapes (s+1) z)) :
    0 ≤ (((plan s k z).zipIdx).map fun u =>
      w u.2 * evaluate (coefficientsAt s k z) f u.1).sum := by
  let a := scores (Code.coefficients s k z) (cells s z f)
  have length : (plan s k z).length = height (s+1) z := by
    have e := congrArg List.length (represents_table (exact_table s k z) f)
    rwa [List.length_map,← Code.archive_eval s k z f,List.length_map,
      Code.archive_length hs hk] at e
  have align := aligns hs hk (exact_table s k z) f
  have u := aligned_sum w _ _ _ align
  rw [List.length_map,length] at u
  simp only [List.zipIdx_map,List.map_map,Function.comp_def,Prod.map,id,zero_add] at u
  have hg : 0 ≤ ∑ i ∈ range (height (s+1) z), w i * readAt a i := by
    have v : Feasible 6 (shapes (s+1) z) a := hv.laws
    obtain ⟨B,hB⟩ := blocks_sum v.2 hw
    apply Decomposed.nonneg
    refine ⟨_,6,B,fun i => readAt a i.val,fun i => w i.val,v.1,?_⟩
    conv_lhs => arg 1; rw [Moments.rows (s+1) z]
    rw [sum_range_add,hB,add_comm]
    congr 1
  exact hg.trans_eq u.symm

end EMCProof.Sparse
