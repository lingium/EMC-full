module

public import EMCProof.CollectTrace2546To2963
public import EMCProof.CollectTrace2963To3162

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace2546To3162 : List Row := srcTrace2546To2963 ++ srcTrace2963To3162
coalesce colTrace2546To3162 2546 616

theorem readyTrace2546To3162 : Collated srcTrace2546To3162 2546 colTrace2546To3162 := by
  refine glue readyTrace2546To2963 readyTrace2963To3162 (by decide +kernel) ?_
  code_refl
end EMCProof.Sparse
