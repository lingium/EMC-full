module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase0To194 : List Row := expandedEqRows ++ expandedBaseRows ++ rowsBase0
coalesce colBase0To194 0 194

theorem readyBase0To194 : Collated srcBase0To194 0 colBase0To194 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
