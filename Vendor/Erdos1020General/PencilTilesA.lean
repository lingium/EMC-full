module

public import Vendor.Erdos1020General.PencilFront

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/PencilTiles.lean -/
section FilePencilTiles
/-! Seven rectangles covering the last quadrant. Each test is a kernel reduction. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

private theorem t00 : tile 1 384 1 192 0 = true := by decide +kernel
private theorem t01 : tile 1 384 1 192 1 = true := by decide +kernel
private theorem t02 : tile 1 384 1 192 2 = true := by decide +kernel
theorem checked0 : runRect 1 1 1 384 1 192 = true := join_tile t00 t01 t02

private theorem t10 : tile 3 384 1 192 0 = true := by decide +kernel
private theorem t11 : tile 3 384 1 192 1 = true := by decide +kernel
private theorem t12 : tile 3 384 1 192 2 = true := by decide +kernel
theorem checked1 : runRect 1 1 3 384 1 192 = true := join_tile t10 t11 t12

private theorem t20 : tile 1 192 3 192 0 = true := by decide +kernel
private theorem t21 : tile 1 192 3 192 1 = true := by decide +kernel
private theorem t22 : tile 1 192 3 192 2 = true := by decide +kernel
theorem checked2 : runRect 1 1 1 192 3 192 = true := join_tile t20 t21 t22

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilTiles
