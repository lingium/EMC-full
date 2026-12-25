module

public import EMCProof.CollectBase719To1034
public import EMCProof.CollectBase1034To2062

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase719To2062 : List Row := srcBase719To1034 ++ srcBase1034To2062
coalesce colBase719To2062 719 1343

theorem readyBase719To2062 : Collated srcBase719To2062 719 colBase719To2062 := by
  refine glue readyBase719To1034 readyBase1034To2062 (by decide +kernel) ?_
  code_refl
end EMCProof.Sparse
