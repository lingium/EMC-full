module

public import EMCProof.Organize

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

noncomputable def srcBase1034To1664 : List Row := rowsBase13 ++ rowsBase14 ++ rowsBase15 ++ rowsBase16
coalesce colBase1034To1664 1034 630

theorem readyBase1034To1664 : Collated srcBase1034To1664 1034 colBase1034To1664 := by
  apply from_transpose
  code_refl
end EMCProof.Sparse
