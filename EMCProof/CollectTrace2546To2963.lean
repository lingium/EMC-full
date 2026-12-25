module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace2546To2963 : List Row := rowsTrace25 ++ rowsTrace27
coalesce colTrace2546To2963 2546 417

theorem readyTrace2546To2963 : Collated srcTrace2546To2963 2546 colTrace2546To2963 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
