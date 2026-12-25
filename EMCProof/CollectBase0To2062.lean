module

public import EMCProof.CollectBase0To719
public import EMCProof.CollectBase719To2062

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase0To2062 : List Row := srcBase0To719 ++ srcBase719To2062
coalesce colBase0To2062 0 2062

theorem readyBase0To2062 : Collated srcBase0To2062 0 colBase0To2062 := by
  refine glue readyBase0To719 readyBase719To2062 (by decide +kernel) ?_
  code_refl

theorem coreColumnLaw : Collated core 0 colBase0To2062 :=
  changeRows (by code_refl) readyBase0To2062
end EMCProof.Sparse
