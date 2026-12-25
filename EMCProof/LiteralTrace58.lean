module

public import EMCProof.Bank148

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

collectRows rowsTrace58 4 2824 210
theorem checkTrace58 :
    run ops (build ops fullScript) (tracePiece58Out) = rowsTrace58.map some := by
  rw [bankReady]
  code_refl
end EMCProof.Sparse
