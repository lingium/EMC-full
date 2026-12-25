module

public import EMCProof.CollectTrace2062To3162
public import EMCProof.CollectTrace3162To5419

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcTrace2062To5419 : List Row := srcTrace2062To3162 ++ srcTrace3162To5419
coalesce colTrace2062To5419 2062 3357

theorem readyTrace2062To5419 : Collated srcTrace2062To5419 2062 colTrace2062To5419 := by
  refine glue readyTrace2062To3162 readyTrace3162To5419 (by decide +kernel) ?_
  code_refl

theorem extraColumnLaw : Collated extra 2062 colTrace2062To5419 :=
  changeRows (by code_refl) readyTrace2062To5419
end EMCProof.Sparse
