module

public import EMCProof.CollectTrace4405To5314
public import EMCProof.CollectTrace5314To5419

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace4405To5419 : List Row := srcTrace4405To5314 ++ srcTrace5314To5419
coalesce colTrace4405To5419 4405 1014

theorem readyTrace4405To5419 : Collated srcTrace4405To5419 4405 colTrace4405To5419 := by
  refine glue readyTrace4405To5314 readyTrace5314To5419 (by decide +kernel) ?_
  code_refl
end EMCProof.Sparse
