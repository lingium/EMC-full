module

public import Vendor.Erdos1020General.PencilGrid
public import Vendor.Erdos1020General.PencilTilesA
public import Vendor.Erdos1020General.PencilTilesB
public import Vendor.Erdos1020General.PencilX
public import Vendor.Erdos1020General.PencilY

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

theorem except_corner {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) (h : m < 24 ∨ r < 24) :
    Signs (exactInputs m r) := by
  rcases Nat.lt_or_ge m 24 with a|a
  · rcases Nat.lt_or_ge r 24 with b|b
    · exact Frac.finite hm hr a b
    exact y_valid hm b (y_checked m hm a)
  exact x_valid a hr (x_checked r hr (by omega))

theorem failed_unsplit : runX 2 3 1 48 = false := by decide +kernel

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilStrips

/- Erdos1020General/PencilComplete.lean -/
section FilePencilComplete
/-! The high variance estimate for every parameter, and matching under just the six remaining regions. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

namespace Calc

theorem corner_complete {m r : ℕ} (hm : 24 ≤ m) (hr : 24 ≤ r) :
    Signs (exactInputs m r) :=
  geometric_cover checked0 checked1 checked2 checked3 checked4 checked5 checked6 hm hr

theorem full : AllSigns := by
  intro m r hm hr
  rcases Nat.lt_or_ge m 24 with h|h
  · exact except_corner hm hr (.inl h)
  rcases Nat.lt_or_ge r 24 with j|j
  · exact except_corner hm hr (.inr j)
  exact corner_complete h j

end Calc

theorem threshold_verified : Threshold := Calc.full.threshold

theorem below_high (p : Frame m r M T) (o : OnLine (m+1) r G H) (ls : LSStatement m r) :
    energy m r G H < 11/10 * (coordinates (m+1) r G H).vStar :=
  threshold_verified p o ls

theorem six_input (w : SixRegions) : AnalyticInput := w.conclusion threshold_verified

theorem sizes_from_six (w : SixRegions) (n r k : ℕ) (hr : 1 ≤ r)
    (hk : 2 ≤ k) : f n r k = if n < k*r then n.choose r else emcBound n r k :=
  w.sizes threshold_verified n r k hr hk

theorem equality_from_six (w : SixRegions) {k : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r)
    (pop : k*r ≤ n) : ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  w.equality threshold_verified hk hr pop

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilComplete
