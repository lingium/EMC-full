module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace5314To5419 : List Row := rowsTrace66
coalesce colTrace5314To5419 5314 105

theorem readyTrace5314To5419 : Collated srcTrace5314To5419 5314 colTrace5314To5419 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
