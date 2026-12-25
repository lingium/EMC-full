module

public import EMCProof.CollectTrace3162To4405
public import EMCProof.CollectTrace4405To5419

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace3162To5419 : List Row := srcTrace3162To4405 ++ srcTrace4405To5419
coalesce colTrace3162To5419 3162 2257

theorem readyTrace3162To5419 : Collated srcTrace3162To5419 3162 colTrace3162To5419 := by
  refine glue readyTrace3162To4405 readyTrace4405To5419 (by decide +kernel) ?_
  code_refl
end EMCProof.Sparse
