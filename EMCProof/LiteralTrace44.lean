module

public import EMCProof.Bank148

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

collectRows rowsTrace44 4 2230 153
theorem checkTrace44 :
    run ops (build ops fullScript) (tracePiece44Out) = rowsTrace44.map some := by
  rw [bankReady]
  code_refl
end EMCProof.Sparse
