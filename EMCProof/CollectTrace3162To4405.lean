module

public import EMCProof.CollectTrace3162To3579
public import EMCProof.CollectTrace3579To4405

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace3162To4405 : List Row := srcTrace3162To3579 ++ srcTrace3579To4405
coalesce colTrace3162To4405 3162 1243

theorem readyTrace3162To4405 : Collated srcTrace3162To4405 3162 colTrace3162To4405 := by
  refine glue readyTrace3162To3579 readyTrace3579To4405 (by decide +kernel) ?_
  code_refl
end EMCProof.Sparse
