module

public import EMCProof.CollectTrace2062To2546
public import EMCProof.CollectTrace2546To3162

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace2062To3162 : List Row := srcTrace2062To2546 ++ srcTrace2546To3162
coalesce colTrace2062To3162 2062 1100

theorem readyTrace2062To3162 : Collated srcTrace2062To3162 2062 colTrace2062To3162 := by
  refine glue readyTrace2062To2546 readyTrace2546To3162 (by decide +kernel) ?_
  code_refl
end EMCProof.Sparse
