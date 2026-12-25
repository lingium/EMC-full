module

public import Vendor.Adapted.Far10SectionInterval

@[expose] public section

/- Adapted from Rasmus Hjulskov, v2.0.0, MIT. See Vendor/README.md.
The scalar table and inequalities are checked in the kernel. -/

/- Erdos1020General/SectionCells04.lean -/
section SrcSectionCells04
/-! Generated from the rational hints by sectiontests.py. Each consecutive
group is checked in the kernel. A final zero covers every remaining rank. -/

namespace Erdos1020.Slice.Ordered.Sections.Ranks

set_option maxHeartbeats 4000000

theorem part4_0 : Covers 4 3 6 := by
  apply runs_ok (last := ⟨10,74000,490,9623,31314⟩)
    (l := [(3,⟨10,74000,490,2744,33924⟩),
      (4,⟨10,74000,490,6202,32489⟩),
      (5,⟨10,74000,490,8258,31754⟩)]) (by decide) (by decide)
  decide +kernel

theorem row4 : Covers 4 3 6 :=
  part4_0

end Erdos1020.Slice.Ordered.Sections.Ranks
end SrcSectionCells04

/- Erdos1020General/SectionCells05.lean -/
section SrcSectionCells05
/-! Generated from the rational hints by sectiontests.py. Each consecutive
group is checked in the kernel. A final zero covers every remaining rank. -/

namespace Erdos1020.Slice.Ordered.Sections.Ranks

set_option maxHeartbeats 4000000

theorem part5_0 : Covers 5 3 8 := by
  apply runs_ok (last := ⟨25,90000,570,8786,41523⟩)
    (l := [(3,⟨25,90000,570,2110,44810⟩),
      (4,⟨25,90000,570,4808,43253⟩),
      (5,⟨25,90000,570,6407,42478⟩),
      (6,⟨25,90000,570,7467,42024⟩),
      (7,⟨25,90000,570,8221,41729⟩)]) (by decide) (by decide)
  decide +kernel

theorem row5 : Covers 5 3 8 :=
  part5_0

end Erdos1020.Slice.Ordered.Sections.Ranks
end SrcSectionCells05
