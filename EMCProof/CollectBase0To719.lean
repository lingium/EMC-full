module

public import EMCProof.CollectBase0To194
public import EMCProof.CollectBase194To719

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase0To719 : List Row := srcBase0To194 ++ srcBase194To719
coalesce colBase0To719 0 719

theorem readyBase0To719 : Collated srcBase0To719 0 colBase0To719 := by
  refine glue readyBase0To194 readyBase194To719 (by decide +kernel) ?_
  code_refl
end EMCProof.Sparse
