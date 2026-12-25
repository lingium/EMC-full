module

public import EMCProof.BankData

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem page0_checked : run ops emptyStore w0 = page0.map some := by code_refl
theorem page1_checked : run ops store0 w1 = page1.map some := by code_refl
theorem page2_checked : run ops store1 w2 = page2.map some := by code_refl
theorem page3_checked : run ops store2 w3 = page3.map some := by code_refl
theorem page4_checked : run ops store3 w4 = page4.map some := by code_refl
theorem page5_checked : run ops store4 w5 = page5.map some := by code_refl
theorem page6_checked : run ops store5 w6 = page6.map some := by code_refl
theorem page7_checked : run ops store6 w7 = page7.map some := by code_refl
theorem page8_checked : run ops store7 w8 = page8.map some := by code_refl
theorem page9_checked : run ops store8 w9 = page9.map some := by code_refl
theorem page10_checked : run ops store9 w10 = page10.map some := by code_refl
theorem page11_checked : run ops store10 w11 = page11.map some := by code_refl
theorem page12_checked : run ops store11 w12 = page12.map some := by code_refl
theorem page13_checked : run ops store12 w13 = page13.map some := by code_refl
theorem page14_checked : run ops store13 w14 = page14.map some := by code_refl
theorem page15_checked : run ops store14 w15 = page15.map some := by code_refl
theorem page16_checked : run ops store15 w16 = page16.map some := by code_refl
theorem page17_checked : run ops store16 w17 = page17.map some := by code_refl
end EMCProof.Sparse
