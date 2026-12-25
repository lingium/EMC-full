module

public import EMCProof.BankData

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem page118_checked : run ops store117 w118 = page118.map some := by code_refl
theorem page119_checked : run ops store118 w119 = page119.map some := by code_refl
theorem page120_checked : run ops store119 w120 = page120.map some := by code_refl
theorem page121_checked : run ops store120 w121 = page121.map some := by code_refl
theorem page122_checked : run ops store121 w122 = page122.map some := by code_refl
theorem page123_checked : run ops store122 w123 = page123.map some := by code_refl
theorem page124_checked : run ops store123 w124 = page124.map some := by code_refl
theorem page125_checked : run ops store124 w125 = page125.map some := by code_refl
theorem page126_checked : run ops store125 w126 = page126.map some := by code_refl
theorem page127_checked : run ops store126 w127 = page127.map some := by code_refl
theorem page128_checked : run ops store127 w128 = page128.map some := by code_refl
theorem page129_checked : run ops store128 w129 = page129.map some := by code_refl
theorem page130_checked : run ops store129 w130 = page130.map some := by code_refl
theorem page131_checked : run ops store130 w131 = page131.map some := by code_refl
theorem page132_checked : run ops store131 w132 = page132.map some := by code_refl
theorem page133_checked : run ops store132 w133 = page133.map some := by code_refl
theorem page134_checked : run ops store133 w134 = page134.map some := by code_refl
theorem page135_checked : run ops store134 w135 = page135.map some := by code_refl
theorem page136_checked : run ops store135 w136 = page136.map some := by code_refl
theorem page137_checked : run ops store136 w137 = page137.map some := by code_refl
end EMCProof.Sparse
