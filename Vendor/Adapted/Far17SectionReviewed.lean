module

public import Vendor.Adapted.Far08SectionFar
public import Vendor.Adapted.Far11SectionCells04
public import Vendor.Adapted.Far12SectionCells06
public import Vendor.Adapted.Far13SectionCells08
public import Vendor.Adapted.Far14SectionCells10
public import Vendor.Adapted.Far15SectionCells12
public import Vendor.Adapted.Far16SectionCells14

@[expose] public section

/- Adapted from Rasmus Hjulskov, v2.0.0, MIT. See Vendor/README.md.
The scalar table and inequalities are checked in the kernel. -/

/- Erdos1020General/SectionReviewed.lean -/
section SrcSectionReviewed
/-! The far-region theorem on the reviewed ranges. All scalar inputs are
computed here in the kernel. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

open Ranks

theorem reviewed : Table := by
  intro k r hr s
  rcases s with ⟨rfl,p⟩ | ⟨rfl,p⟩ | ⟨rfl,p⟩ | ⟨rfl,p⟩ | h
  · exact row4 r hr ⟨hr,Or.inr p⟩
  · exact row5 r hr ⟨hr,Or.inr p⟩
  · exact row6 r hr ⟨hr,Or.inr p⟩
  · exact row7 r hr ⟨hr,Or.inr p⟩
  · have c : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row8 r hr ⟨hr,Or.inl rfl⟩
    · exact row9 r hr ⟨hr,Or.inl rfl⟩
    · exact row10 r hr ⟨hr,Or.inl rfl⟩
    · exact row11 r hr ⟨hr,Or.inl rfl⟩
    · exact row12 r hr ⟨hr,Or.inl rfl⟩
    · exact row13 r hr ⟨hr,Or.inl rfl⟩
    · exact row14 r hr ⟨hr,Or.inl rfl⟩
    · exact row15 r hr ⟨hr,Or.inl rfl⟩

open Traces Traces.Moments

theorem far_reviewed {n k r : ℕ} (hk : Reviewed k r) {u : Setup n k r} :
    ¬ Admissible u .far := by
  intro o
  have h : n = (k+1)*r-1 := o.frame.ground
  subst n
  exact table_exclusion reviewed o.frame.hr hk o

end Erdos1020.Slice.Ordered.Sections
end SrcSectionReviewed
