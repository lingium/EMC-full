module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace3579To4405 : List Row := rowsTrace35 ++ rowsTrace37 ++ rowsTrace39 ++ rowsTrace41 ++ rowsTrace42
coalesce colTrace3579To4405 3579 826

theorem readyTrace3579To4405 : Collated srcTrace3579To4405 3579 colTrace3579To4405 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
