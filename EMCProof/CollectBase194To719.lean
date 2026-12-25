module

public import EMCProof.CollectBase194To509
public import EMCProof.CollectBase509To719

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase194To719 : List Row := srcBase194To509 ++ srcBase509To719
coalesce colBase194To719 194 525

theorem readyBase194To719 : Collated srcBase194To719 194 colBase194To719 := by
  refine glue readyBase194To509 readyBase509To719 (by decide +kernel) ?_
  code_refl
end EMCProof.Sparse
