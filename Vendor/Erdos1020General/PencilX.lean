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

private theorem x3 : xCheck 3 = true := by decide +kernel
private theorem x4 : xCheck 4 = true := by decide +kernel
private theorem x5 : xCheck 5 = true := by decide +kernel
private theorem x6 : xCheck 6 = true := by decide +kernel
private theorem x7 : xCheck 7 = true := by decide +kernel
private theorem x8 : xCheck 8 = true := by decide +kernel
private theorem x9 : xCheck 9 = true := by decide +kernel
private theorem x10 : xCheck 10 = true := by decide +kernel
private theorem x11 : xCheck 11 = true := by decide +kernel
private theorem x12 : xCheck 12 = true := by decide +kernel
private theorem x13 : xCheck 13 = true := by decide +kernel
private theorem x14 : xCheck 14 = true := by decide +kernel
private theorem x15 : xCheck 15 = true := by decide +kernel
private theorem x16 : xCheck 16 = true := by decide +kernel
private theorem x17 : xCheck 17 = true := by decide +kernel
private theorem x18 : xCheck 18 = true := by decide +kernel
private theorem x19 : xCheck 19 = true := by decide +kernel
private theorem x20 : xCheck 20 = true := by decide +kernel
private theorem x21 : xCheck 21 = true := by decide +kernel
private theorem x22 : xCheck 22 = true := by decide +kernel
private theorem x23 : xCheck 23 = true := by decide +kernel

theorem x_checked (r : ℕ) (h : 3 ≤ r) (u : r < 24) : xCheck r = true := by
  interval_cases r
  · exact x3
  · exact x4
  · exact x5
  · exact x6
  · exact x7
  · exact x8
  · exact x9
  · exact x10
  · exact x11
  · exact x12
  · exact x13
  · exact x14
  · exact x15
  · exact x16
  · exact x17
  · exact x18
  · exact x19
  · exact x20
  · exact x21
  · exact x22
  · exact x23

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilStrips
