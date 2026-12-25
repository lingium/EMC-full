module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace4405To5314 : List Row := rowsTrace43 ++ rowsTrace44 ++ rowsTrace45 ++ rowsTrace50 ++ rowsTrace58
coalesce colTrace4405To5314 4405 909

theorem readyTrace4405To5314 : Collated srcTrace4405To5314 4405 colTrace4405To5314 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
