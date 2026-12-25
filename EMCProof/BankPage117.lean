module

public import EMCProof.BankData

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code Tape
namespace EMCProof.Sparse
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

theorem page98_checked : run ops store97 w98 = page98.map some := by code_refl
theorem page99_checked : run ops store98 w99 = page99.map some := by code_refl
theorem page100_checked : run ops store99 w100 = page100.map some := by code_refl
theorem page101_checked : run ops store100 w101 = page101.map some := by code_refl
theorem page102_checked : run ops store101 w102 = page102.map some := by code_refl
theorem page103_checked : run ops store102 w103 = page103.map some := by code_refl
theorem page104_checked : run ops store103 w104 = page104.map some := by code_refl
theorem page105_checked : run ops store104 w105 = page105.map some := by code_refl
theorem page106_checked : run ops store105 w106 = page106.map some := by code_refl
theorem page107_checked : run ops store106 w107 = page107.map some := by code_refl
theorem page108_checked : run ops store107 w108 = page108.map some := by code_refl
theorem page109_checked : run ops store108 w109 = page109.map some := by code_refl
theorem page110_checked : run ops store109 w110 = page110.map some := by code_refl
theorem page111_checked : run ops store110 w111 = page111.map some := by code_refl
theorem page112_checked : run ops store111 w112 = page112.map some := by code_refl
theorem page113_checked : run ops store112 w113 = page113.map some := by code_refl
theorem page114_checked : run ops store113 w114 = page114.map some := by code_refl
theorem page115_checked : run ops store114 w115 = page115.map some := by code_refl
theorem page116_checked : run ops store115 w116 = page116.map some := by code_refl
theorem page117_checked : run ops store116 w117 = page117.map some := by code_refl
end EMCProof.Sparse
