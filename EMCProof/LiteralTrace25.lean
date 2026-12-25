module

public import EMCProof.Bank148

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

collectRows rowsTrace25 4 266 207
theorem checkTrace25 :
    run ops (build ops fullScript) (tracePiece25Out) = rowsTrace25.map some := by
  rw [bankReady]
  code_refl
end EMCProof.Sparse
