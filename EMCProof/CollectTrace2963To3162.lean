module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace2963To3162 : List Row := rowsTrace29
coalesce colTrace2963To3162 2963 199

theorem readyTrace2963To3162 : Collated srcTrace2963To3162 2963 colTrace2963To3162 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
