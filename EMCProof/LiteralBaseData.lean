module

public import EMCProof.LiteralBase0
public import EMCProof.LiteralBase8
public import EMCProof.LiteralBase9
public import EMCProof.LiteralBase10
public import EMCProof.LiteralBase11
public import EMCProof.LiteralBase12
public import EMCProof.LiteralBase13
public import EMCProof.LiteralBase14
public import EMCProof.LiteralBase15
public import EMCProof.LiteralBase16
public import EMCProof.LiteralBase17
public import EMCProof.LiteralBase23

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

noncomputable def expandedBaseData : List Row :=
  rowsBase0 ++ rowsBase8 ++ rowsBase9 ++ rowsBase10 ++ rowsBase11 ++ rowsBase12 ++ rowsBase13 ++ rowsBase14 ++ rowsBase15 ++ rowsBase16 ++ rowsBase17 ++ rowsBase23

theorem baseData_collected :
    run ops (build ops fullScript) baseDataOut = expandedBaseData.map some := by
  simp only [baseDataOut,expandedBaseData,List.map_append,run_append,
    checkBase0,
    checkBase8,
    checkBase9,
    checkBase10,
    checkBase11,
    checkBase12,
    checkBase13,
    checkBase14,
    checkBase15,
    checkBase16,
    checkBase17,
    checkBase23]

end EMCProof.Sparse
