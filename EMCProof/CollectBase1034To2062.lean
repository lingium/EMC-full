module

public import EMCProof.CollectBase1034To1664
public import EMCProof.CollectBase1664To2062

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase1034To2062 : List Row := srcBase1034To1664 ++ srcBase1664To2062
coalesce colBase1034To2062 1034 1028

theorem readyBase1034To2062 : Collated srcBase1034To2062 1034 colBase1034To2062 := by
  refine glue readyBase1034To1664 readyBase1664To2062 (by decide +kernel) ?_
  code_refl
end EMCProof.Sparse
