module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace3162To3579 : List Row := rowsTrace31 ++ rowsTrace33 ++ rowsTrace34
coalesce colTrace3162To3579 3162 417

theorem readyTrace3162To3579 : Collated srcTrace3162To3579 3162 colTrace3162To3579 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
