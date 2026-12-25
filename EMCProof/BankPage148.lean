module

public import EMCProof.BankData

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem page138_checked : run ops store137 w138 = page138.map some := by code_refl
theorem page139_checked : run ops store138 w139 = page139.map some := by code_refl
theorem page140_checked : run ops store139 w140 = page140.map some := by code_refl
theorem page141_checked : run ops store140 w141 = page141.map some := by code_refl
theorem page142_checked : run ops store141 w142 = page142.map some := by code_refl
theorem page143_checked : run ops store142 w143 = page143.map some := by code_refl
theorem page144_checked : run ops store143 w144 = page144.map some := by code_refl
theorem page145_checked : run ops store144 w145 = page145.map some := by code_refl
theorem page146_checked : run ops store145 w146 = page146.map some := by code_refl
theorem page147_checked : run ops store146 w147 = page147.map some := by code_refl
theorem page148_checked : run ops store147 w148 = page148.map some := by code_refl
end EMCProof.Sparse
