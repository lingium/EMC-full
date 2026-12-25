module

public import EMCProof.Bank148

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

collectRows rowsTrace39 4 1708 141
theorem checkTrace39 :
    run ops (build ops fullScript) (tracePiece39Out) = rowsTrace39.map some := by
  rw [bankReady]
  code_refl
end EMCProof.Sparse
