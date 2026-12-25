module

public import EMCProof.BankData

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem page78_checked : run ops store77 w78 = page78.map some := by code_refl
theorem page79_checked : run ops store78 w79 = page79.map some := by code_refl
theorem page80_checked : run ops store79 w80 = page80.map some := by code_refl
theorem page81_checked : run ops store80 w81 = page81.map some := by code_refl
theorem page82_checked : run ops store81 w82 = page82.map some := by code_refl
theorem page83_checked : run ops store82 w83 = page83.map some := by code_refl
theorem page84_checked : run ops store83 w84 = page84.map some := by code_refl
theorem page85_checked : run ops store84 w85 = page85.map some := by code_refl
theorem page86_checked : run ops store85 w86 = page86.map some := by code_refl
theorem page87_checked : run ops store86 w87 = page87.map some := by code_refl
theorem page88_checked : run ops store87 w88 = page88.map some := by code_refl
theorem page89_checked : run ops store88 w89 = page89.map some := by code_refl
theorem page90_checked : run ops store89 w90 = page90.map some := by code_refl
theorem page91_checked : run ops store90 w91 = page91.map some := by code_refl
theorem page92_checked : run ops store91 w92 = page92.map some := by code_refl
theorem page93_checked : run ops store92 w93 = page93.map some := by code_refl
theorem page94_checked : run ops store93 w94 = page94.map some := by code_refl
theorem page95_checked : run ops store94 w95 = page95.map some := by code_refl
theorem page96_checked : run ops store95 w96 = page96.map some := by code_refl
theorem page97_checked : run ops store96 w97 = page97.map some := by code_refl
end EMCProof.Sparse
