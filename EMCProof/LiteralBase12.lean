module

public import EMCProof.Bank148

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

collectRows rowsBase12 3 808 210
theorem checkBase12 :
    run ops (build ops fullScript) (basePiece12Out) = rowsBase12.map some := by
  rw [bankReady]
  code_refl
end EMCProof.Sparse
