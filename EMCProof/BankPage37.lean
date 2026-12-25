module

public import EMCProof.BankData

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem page18_checked : run ops store17 w18 = page18.map some := by code_refl
theorem page19_checked : run ops store18 w19 = page19.map some := by code_refl
theorem page20_checked : run ops store19 w20 = page20.map some := by code_refl
theorem page21_checked : run ops store20 w21 = page21.map some := by code_refl
theorem page22_checked : run ops store21 w22 = page22.map some := by code_refl
theorem page23_checked : run ops store22 w23 = page23.map some := by code_refl
theorem page24_checked : run ops store23 w24 = page24.map some := by code_refl
theorem page25_checked : run ops store24 w25 = page25.map some := by code_refl
theorem page26_checked : run ops store25 w26 = page26.map some := by code_refl
theorem page27_checked : run ops store26 w27 = page27.map some := by code_refl
theorem page28_checked : run ops store27 w28 = page28.map some := by code_refl
theorem page29_checked : run ops store28 w29 = page29.map some := by code_refl
theorem page30_checked : run ops store29 w30 = page30.map some := by code_refl
theorem page31_checked : run ops store30 w31 = page31.map some := by code_refl
theorem page32_checked : run ops store31 w32 = page32.map some := by code_refl
theorem page33_checked : run ops store32 w33 = page33.map some := by code_refl
theorem page34_checked : run ops store33 w34 = page34.map some := by code_refl
theorem page35_checked : run ops store34 w35 = page35.map some := by code_refl
theorem page36_checked : run ops store35 w36 = page36.map some := by code_refl
theorem page37_checked : run ops store36 w37 = page37.map some := by code_refl
end EMCProof.Sparse
