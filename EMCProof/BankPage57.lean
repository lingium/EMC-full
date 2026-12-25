module

public import EMCProof.BankData

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem page38_checked : run ops store37 w38 = page38.map some := by code_refl
theorem page39_checked : run ops store38 w39 = page39.map some := by code_refl
theorem page40_checked : run ops store39 w40 = page40.map some := by code_refl
theorem page41_checked : run ops store40 w41 = page41.map some := by code_refl
theorem page42_checked : run ops store41 w42 = page42.map some := by code_refl
theorem page43_checked : run ops store42 w43 = page43.map some := by code_refl
theorem page44_checked : run ops store43 w44 = page44.map some := by code_refl
theorem page45_checked : run ops store44 w45 = page45.map some := by code_refl
theorem page46_checked : run ops store45 w46 = page46.map some := by code_refl
theorem page47_checked : run ops store46 w47 = page47.map some := by code_refl
theorem page48_checked : run ops store47 w48 = page48.map some := by code_refl
theorem page49_checked : run ops store48 w49 = page49.map some := by code_refl
theorem page50_checked : run ops store49 w50 = page50.map some := by code_refl
theorem page51_checked : run ops store50 w51 = page51.map some := by code_refl
theorem page52_checked : run ops store51 w52 = page52.map some := by code_refl
theorem page53_checked : run ops store52 w53 = page53.map some := by code_refl
theorem page54_checked : run ops store53 w54 = page54.map some := by code_refl
theorem page55_checked : run ops store54 w55 = page55.map some := by code_refl
theorem page56_checked : run ops store55 w56 = page56.map some := by code_refl
theorem page57_checked : run ops store56 w57 = page57.map some := by code_refl
end EMCProof.Sparse
