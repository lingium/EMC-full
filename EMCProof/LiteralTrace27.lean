module

public import EMCProof.Bank148

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

collectRows rowsTrace27 4 473 210
theorem checkTrace27 :
    run ops (build ops fullScript) (tracePiece27Out) = rowsTrace27.map some := by
  rw [bankReady]
  code_refl
end EMCProof.Sparse
