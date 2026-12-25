module

public import EMCProof.Bank148

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

collectRows rowsBase17 3 1648 210
theorem checkBase17 :
    run ops (build ops fullScript) (basePiece17Out) = rowsBase17.map some := by
  rw [bankReady]
  code_refl
end EMCProof.Sparse
