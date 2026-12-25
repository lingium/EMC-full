module

public import EMCProof.Collect

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 25000000
set_option maxRecDepth 32000

collectRows expandedEqRows 0 0 6

theorem eqRows_collected :
    run ops (build ops fullScript) eqRowsOut = expandedEqRows.map some := by code_refl

end EMCProof.Sparse
