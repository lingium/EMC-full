module

public import EMCProof.LiteralTrace0
public import EMCProof.LiteralTrace23
public import EMCProof.LiteralTrace25
public import EMCProof.LiteralTrace27
public import EMCProof.LiteralTrace29
public import EMCProof.LiteralTrace31
public import EMCProof.LiteralTrace33
public import EMCProof.LiteralTrace34
public import EMCProof.LiteralTrace35
public import EMCProof.LiteralTrace37
public import EMCProof.LiteralTrace39
public import EMCProof.LiteralTrace41
public import EMCProof.LiteralTrace42
public import EMCProof.LiteralTrace43
public import EMCProof.LiteralTrace44
public import EMCProof.LiteralTrace45
public import EMCProof.LiteralTrace50
public import EMCProof.LiteralTrace58
public import EMCProof.LiteralTrace66

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

noncomputable def expandedTraceData : List Row :=
  rowsTrace0 ++ rowsTrace23 ++ rowsTrace25 ++ rowsTrace27 ++ rowsTrace29 ++ rowsTrace31 ++ rowsTrace33 ++ rowsTrace34 ++ rowsTrace35 ++ rowsTrace37 ++ rowsTrace39 ++ rowsTrace41 ++ rowsTrace42 ++ rowsTrace43 ++ rowsTrace44 ++ rowsTrace45 ++ rowsTrace50 ++ rowsTrace58 ++ rowsTrace66

theorem traceData_collected :
    run ops (build ops fullScript) traceDataOut = expandedTraceData.map some := by
  simp only [traceDataOut,expandedTraceData,List.map_append,run_append,
    checkTrace0,
    checkTrace23,
    checkTrace25,
    checkTrace27,
    checkTrace29,
    checkTrace31,
    checkTrace33,
    checkTrace34,
    checkTrace35,
    checkTrace37,
    checkTrace39,
    checkTrace41,
    checkTrace42,
    checkTrace43,
    checkTrace44,
    checkTrace45,
    checkTrace50,
    checkTrace58,
    checkTrace66]

end EMCProof.Sparse
