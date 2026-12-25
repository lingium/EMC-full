module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase719To1034 : List Row := rowsBase11 ++ rowsBase12
coalesce colBase719To1034 719 315

theorem readyBase719To1034 : Collated srcBase719To1034 719 colBase719To1034 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
