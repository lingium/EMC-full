module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace2062To2546 : List Row := expandedTraceRows ++ rowsTrace0 ++ rowsTrace23
coalesce colTrace2062To2546 2062 484

theorem readyTrace2062To2546 : Collated srcTrace2062To2546 2062 colTrace2062To2546 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
