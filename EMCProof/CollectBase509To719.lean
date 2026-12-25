module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase509To719 : List Row := rowsBase10
coalesce colBase509To719 509 210

theorem readyBase509To719 : Collated srcBase509To719 509 colBase509To719 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
