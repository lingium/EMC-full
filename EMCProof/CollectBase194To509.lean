module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase194To509 : List Row := rowsBase8 ++ rowsBase9
coalesce colBase194To509 194 315

theorem readyBase194To509 : Collated srcBase194To509 194 colBase194To509 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
