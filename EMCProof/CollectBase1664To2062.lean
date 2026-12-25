module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase1664To2062 : List Row := rowsBase17 ++ rowsBase23
coalesce colBase1664To2062 1664 398

theorem readyBase1664To2062 : Collated srcBase1664To2062 1664 colBase1664To2062 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
