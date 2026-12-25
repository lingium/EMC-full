module

public import EMCProof.Receipts
public import EMCProof.CollectBase0To2062
public import EMCProof.CollectTrace2062To5419

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Symbolic Erdos1020.Slice.Traces.Moments
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

coalesce colMarked 0 5419

theorem combined : Collated (core++extra) 0 colMarked := by
  refine glue coreColumnLaw extraColumnLaw (by rw [zero_add,core_length]) ?_
  code_refl

noncomputable def selected (b : Bool) : Columns :=
  if b then colMarked else colBase0To2062

theorem collated (b : Bool) :
    Collated (core ++ if b then extra else []) 0 (selected b) := by
  cases b
  · rw [ite_eq_right (by decide),List.append_nil]
    exact coreColumnLaw
  exact combined

end EMCProof.Sparse
