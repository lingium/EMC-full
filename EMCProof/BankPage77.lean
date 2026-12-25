module

public import EMCProof.BankData

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem page58_checked : run ops store57 w58 = page58.map some := by code_refl
theorem page59_checked : run ops store58 w59 = page59.map some := by code_refl
theorem page60_checked : run ops store59 w60 = page60.map some := by code_refl
theorem page61_checked : run ops store60 w61 = page61.map some := by code_refl
theorem page62_checked : run ops store61 w62 = page62.map some := by code_refl
theorem page63_checked : run ops store62 w63 = page63.map some := by code_refl
theorem page64_checked : run ops store63 w64 = page64.map some := by code_refl
theorem page65_checked : run ops store64 w65 = page65.map some := by code_refl
theorem page66_checked : run ops store65 w66 = page66.map some := by code_refl
theorem page67_checked : run ops store66 w67 = page67.map some := by code_refl
theorem page68_checked : run ops store67 w68 = page68.map some := by code_refl
theorem page69_checked : run ops store68 w69 = page69.map some := by code_refl
theorem page70_checked : run ops store69 w70 = page70.map some := by code_refl
theorem page71_checked : run ops store70 w71 = page71.map some := by code_refl
theorem page72_checked : run ops store71 w72 = page72.map some := by code_refl
theorem page73_checked : run ops store72 w73 = page73.map some := by code_refl
theorem page74_checked : run ops store73 w74 = page74.map some := by code_refl
theorem page75_checked : run ops store74 w75 = page75.map some := by code_refl
theorem page76_checked : run ops store75 w76 = page76.map some := by code_refl
theorem page77_checked : run ops store76 w77 = page77.map some := by code_refl
end EMCProof.Sparse
