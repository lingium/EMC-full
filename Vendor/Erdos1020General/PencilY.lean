module

public import Vendor.Erdos1020General.PencilFront

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/PencilStrips.lean -/
section FilePencilStrips
/-! Kernel computation of both infinite strips. Twelve horizontal intervals are bisected. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private theorem y2 : yCheck 2 = true := by decide +kernel
private theorem y3 : yCheck 3 = true := by decide +kernel
private theorem y4 : yCheck 4 = true := by decide +kernel
private theorem y5 : yCheck 5 = true := by decide +kernel
private theorem y6 : yCheck 6 = true := by decide +kernel
private theorem y7 : yCheck 7 = true := by decide +kernel
private theorem y8 : yCheck 8 = true := by decide +kernel
private theorem y9 : yCheck 9 = true := by decide +kernel
private theorem y10 : yCheck 10 = true := by decide +kernel
private theorem y11 : yCheck 11 = true := by decide +kernel
private theorem y12 : yCheck 12 = true := by decide +kernel
private theorem y13 : yCheck 13 = true := by decide +kernel
private theorem y14 : yCheck 14 = true := by decide +kernel
private theorem y15 : yCheck 15 = true := by decide +kernel
private theorem y16 : yCheck 16 = true := by decide +kernel
private theorem y17 : yCheck 17 = true := by decide +kernel
private theorem y18 : yCheck 18 = true := by decide +kernel
private theorem y19 : yCheck 19 = true := by decide +kernel
private theorem y20 : yCheck 20 = true := by decide +kernel
private theorem y21 : yCheck 21 = true := by decide +kernel
private theorem y22 : yCheck 22 = true := by decide +kernel
private theorem y23 : yCheck 23 = true := by decide +kernel

theorem y_checked (m : ℕ) (h : 2 ≤ m) (u : m < 24) : yCheck m = true := by
  interval_cases m
  · exact y2
  · exact y3
  · exact y4
  · exact y5
  · exact y6
  · exact y7
  · exact y8
  · exact y9
  · exact y10
  · exact y11
  · exact y12
  · exact y13
  · exact y14
  · exact y15
  · exact y16
  · exact y17
  · exact y18
  · exact y19
  · exact y20
  · exact y21
  · exact y22
  · exact y23

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilStrips
