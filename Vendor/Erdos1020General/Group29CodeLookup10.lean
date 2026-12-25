module

public import Vendor.Erdos1020General.Group28CodeLookup06

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/CodeLookup10.lean -/
section FileCodeLookup10
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red11251 : Term Key := (.mul .one (.mul .one (.atom Dict.k132)))
def entry755 : Entry := ⟨Dict.k132,(.mul .one red11251),fun _ _ => by code_refl⟩
def red11255 : Term Key := (.mul .one (.mul .one (.atom Dict.k136)))
def entry756 : Entry := ⟨Dict.k136,(.mul .one red11255),fun _ _ => by code_refl⟩
def red11259 : Term Key := (.mul .one (.mul .one (.atom Dict.k152)))
def entry757 : Entry := ⟨Dict.k152,(.mul .one red11259),fun _ _ => by code_refl⟩
def entry758 : Entry := ⟨Dict.k168,(.mul .one (.mul .one (.mul .one (.atom Dict.k168)))),fun _ _ => by code_refl⟩
def entry759 : Entry := ⟨Dict.k25,(.mul .one red2644),fun _ _ => by code_refl⟩
def entry760 : Entry := ⟨(.moment .h (.raw [1,1,2,1,1,1,1])),(.mul .one red11206),fun _ _ => by code_refl⟩
def entry761 : Entry := ⟨(.moment .h (.raw [1,1,2,1,1,1])),(.mul .one red11214),fun _ _ => by code_refl⟩
def entry762 : Entry := ⟨(.moment .h (.raw [1,1,2,1,1,2])),(.mul .one red11226),fun _ _ => by code_refl⟩
def entry763 : Entry := ⟨(.moment .h (.raw [1,1,2,1,1])),(.mul .one red11230),fun _ _ => by code_refl⟩
def entry764 : Entry := ⟨(.moment .h (.raw [1,1,2,1,2])),(.mul .one red11243),fun _ _ => by code_refl⟩
def entry765 : Entry := ⟨(.moment .h (.raw [1,1,2,1,3])),(.mul .one red11247),fun _ _ => by code_refl⟩
def entry766 : Entry := ⟨(.moment .h (.raw [1,1,2,1])),(.mul .one red11251),fun _ _ => by code_refl⟩
def red11268 : Term Key := (.mul .one (.mul .one (.atom Dict.k179)))
def entry767 : Entry := ⟨Dict.k179,(.mul .one red11268),fun _ _ => by code_refl⟩
def red11272 : Term Key := (.mul .one (.mul .one (.atom Dict.k141)))
def entry768 : Entry := ⟨Dict.k141,(.mul .one red11272),fun _ _ => by code_refl⟩
def red11276 : Term Key := (.mul .one (.mul .one (.atom Dict.k157)))
def entry769 : Entry := ⟨Dict.k157,(.mul .one red11276),fun _ _ => by code_refl⟩
def red11280 : Term Key := (.mul .one (.mul .one (.atom Dict.k174)))
def entry770 : Entry := ⟨Dict.k174,(.mul .one red11280),fun _ _ => by code_refl⟩
def entry771 : Entry := ⟨Dict.k26,(.mul .one red2658),fun _ _ => by code_refl⟩
def red11285 : Term Key := (.mul .one (.mul .one (.atom Dict.k184)))
def entry772 : Entry := ⟨Dict.k184,(.mul .one red11285),fun _ _ => by code_refl⟩
def entry773 : Entry := ⟨Dict.k27,(.mul .one red2672),fun _ _ => by code_refl⟩
def red11290 : Term Key := (.mul .one (.mul .one (.atom Dict.k135)))
def entry774 : Entry := ⟨Dict.k135,(.mul .one red11290),fun _ _ => by code_refl⟩
def entry775 : Entry := ⟨Dict.k151,(.mul .one (.mul .one (.mul .one (.atom Dict.k151)))),fun _ _ => by code_refl⟩
def entry776 : Entry := ⟨Dict.k167,(.mul .one (.mul .one (.mul .one (.atom Dict.k167)))),fun _ _ => by code_refl⟩
def entry777 : Entry := ⟨Dict.k22,(.mul .one red2605),fun _ _ => by code_refl⟩
def entry778 : Entry := ⟨(.moment .h (.raw [1,2,1,1,1,1])),(.mul .one red11214),fun _ _ => by code_refl⟩
def entry779 : Entry := ⟨(.moment .h (.raw [1,2,1,1,1])),(.mul .one red11230),fun _ _ => by code_refl⟩
def entry780 : Entry := ⟨(.moment .h (.raw [1,2,1,1,2])),(.mul .one red11243),fun _ _ => by code_refl⟩
def entry781 : Entry := ⟨(.moment .h (.raw [1,2,1,1])),(.mul .one red11251),fun _ _ => by code_refl⟩
def entry782 : Entry := ⟨(.moment .h (.raw [1,2,1,2])),(.mul .one red11272),fun _ _ => by code_refl⟩
def entry783 : Entry := ⟨(.moment .h (.raw [1,2,1,3])),(.mul .one red11276),fun _ _ => by code_refl⟩
def entry784 : Entry := ⟨(.moment .h (.raw [1,2,1])),(.mul .one red2658),fun _ _ => by code_refl⟩
def red11303 : Term Key := (.mul .one (.mul .one (.atom Dict.k181)))
def entry785 : Entry := ⟨Dict.k181,(.mul .one red11303),fun _ _ => by code_refl⟩
def red11307 : Term Key := (.mul .one (.mul .one (.atom Dict.k178)))
def entry786 : Entry := ⟨Dict.k178,(.mul .one red11307),fun _ _ => by code_refl⟩
def red11311 : Term Key := (.mul .one (.mul .one (.atom Dict.k138)))
def entry787 : Entry := ⟨Dict.k138,(.mul .one red11311),fun _ _ => by code_refl⟩
def red11315 : Term Key := (.mul .one (.mul .one (.atom Dict.k140)))
def entry788 : Entry := ⟨Dict.k140,(.mul .one red11315),fun _ _ => by code_refl⟩
def red11319 : Term Key := (.mul .one (.mul .one (.atom Dict.k156)))
def entry789 : Entry := ⟨Dict.k156,(.mul .one red11319),fun _ _ => by code_refl⟩
def entry790 : Entry := ⟨Dict.k173,(.mul .one (.mul .one (.mul .one (.atom Dict.k173)))),fun _ _ => by code_refl⟩
def entry791 : Entry := ⟨Dict.k23,(.mul .one red2248),fun _ _ => by code_refl⟩
def entry792 : Entry := ⟨(.moment .h (.raw [1,3,1,1,1,1])),(.mul .one red11218),fun _ _ => by code_refl⟩
def entry793 : Entry := ⟨(.moment .h (.raw [1,3,1,1,1])),(.mul .one red11234),fun _ _ => by code_refl⟩
def entry794 : Entry := ⟨(.moment .h (.raw [1,3,1,1,2])),(.mul .one red11247),fun _ _ => by code_refl⟩
def entry795 : Entry := ⟨(.moment .h (.raw [1,3,1,1])),(.mul .one red11255),fun _ _ => by code_refl⟩
def entry796 : Entry := ⟨(.moment .h (.raw [1,3,1,2])),(.mul .one red11276),fun _ _ => by code_refl⟩
def entry797 : Entry := ⟨(.moment .h (.raw [1,3,1,3])),(.mul .one red11285),fun _ _ => by code_refl⟩
def entry798 : Entry := ⟨(.moment .h (.raw [1,3,1])),(.mul .one red2672),fun _ _ => by code_refl⟩
def entry799 : Entry := ⟨(.moment .h (.raw [1,3,2,2])),(.mul .one red11307),fun _ _ => by code_refl⟩
def entry800 : Entry := ⟨(.moment .h (.raw [1,3,2])),(.mul .one red11315),fun _ _ => by code_refl⟩
def red11328 : Term Key := (.mul .one (.mul .one (.atom Dict.k160)))
def entry801 : Entry := ⟨Dict.k160,(.mul .one red11328),fun _ _ => by code_refl⟩
def red11332 : Term Key := (.mul .one (.mul .one (.atom Dict.k183)))
def entry802 : Entry := ⟨Dict.k183,(.mul .one red11332),fun _ _ => by code_refl⟩
def entry803 : Entry := ⟨Dict.k24,(.mul .one red2627),fun _ _ => by code_refl⟩
def red11335 : Term Key := (.mul .one (.mul .one (.atom Dict.k44)))
def entry804 : Entry := ⟨Dict.k44,(.mul .one red11335),fun _ _ => by code_refl⟩
def entry805 : Entry := ⟨Dict.k134,(.mul .one (.mul .one (.mul .one (.atom Dict.k134)))),fun _ _ => by code_refl⟩
def entry806 : Entry := ⟨Dict.k150,(.mul .one (.mul .one (.mul .one (.atom Dict.k150)))),fun _ _ => by code_refl⟩
def entry807 : Entry := ⟨Dict.k166,(.mul .one (.mul .one (.mul .one (.atom Dict.k166)))),fun _ _ => by code_refl⟩
def entry808 : Entry := ⟨Dict.k3,(.mul .one red2562),fun _ _ => by code_refl⟩
def entry809 : Entry := ⟨(.moment .h (.raw [2,1,1,1,1])),(.mul .one red11230),fun _ _ => by code_refl⟩
def entry810 : Entry := ⟨(.moment .h (.raw [2,1,1,1])),(.mul .one red11251),fun _ _ => by code_refl⟩
def entry811 : Entry := ⟨(.moment .h (.raw [2,1,1,2])),(.mul .one red11272),fun _ _ => by code_refl⟩
def entry812 : Entry := ⟨(.moment .h (.raw [2,1,1])),(.mul .one red2658),fun _ _ => by code_refl⟩
def entry813 : Entry := ⟨(.moment .h (.raw [2,1,2])),(.mul .one red11311),fun _ _ => by code_refl⟩
def entry814 : Entry := ⟨(.moment .h (.raw [2,1,3])),(.mul .one red11315),fun _ _ => by code_refl⟩
def entry815 : Entry := ⟨(.moment .h (.raw [2,1])),(.mul .one red2248),fun _ _ => by code_refl⟩
def entry816 : Entry := ⟨(.moment .h (.raw [2,2,1,1,1,1])),(.mul .one red11226),fun _ _ => by code_refl⟩
def entry817 : Entry := ⟨(.moment .h (.raw [2,2,1,1,1])),(.mul .one red11243),fun _ _ => by code_refl⟩
def entry818 : Entry := ⟨(.moment .h (.raw [2,2,1,1,2])),(.mul .one red11268),fun _ _ => by code_refl⟩
def entry819 : Entry := ⟨(.moment .h (.raw [2,2,1,1])),(.mul .one red11272),fun _ _ => by code_refl⟩
def entry820 : Entry := ⟨(.moment .h (.raw [2,2,1,2])),(.mul .one red11303),fun _ _ => by code_refl⟩
def entry821 : Entry := ⟨(.moment .h (.raw [2,2,1,3])),(.mul .one red11307),fun _ _ => by code_refl⟩
def entry822 : Entry := ⟨(.moment .h (.raw [2,2,1])),(.mul .one red11311),fun _ _ => by code_refl⟩
def red11352 : Term Key := (.mul .one (.mul .one (.atom Dict.k186)))
def entry823 : Entry := ⟨Dict.k186,(.mul .one red11352),fun _ _ => by code_refl⟩
def red11356 : Term Key := (.mul .one (.mul .one (.atom Dict.k142)))
def entry824 : Entry := ⟨Dict.k142,(.mul .one red11356),fun _ _ => by code_refl⟩
def red11360 : Term Key := (.mul .one (.mul .one (.atom Dict.k180)))
def entry825 : Entry := ⟨Dict.k180,(.mul .one red11360),fun _ _ => by code_refl⟩
def red11364 : Term Key := (.mul .one (.mul .one (.atom Dict.k177)))
def entry826 : Entry := ⟨Dict.k177,(.mul .one red11364),fun _ _ => by code_refl⟩
def entry827 : Entry := ⟨Dict.k34,(.mul .one red2265),fun _ _ => by code_refl⟩
def entry828 : Entry := ⟨Dict.k185,(.mul .one (.mul .one (.mul .one (.atom Dict.k185)))),fun _ _ => by code_refl⟩
def entry829 : Entry := ⟨Dict.k36,(.mul .one red2282),fun _ _ => by code_refl⟩
def red11374 : Term Key := (.mul .one (.mul .one (.atom Dict.k139)))
def entry830 : Entry := ⟨Dict.k139,(.mul .one red11374),fun _ _ => by code_refl⟩
def entry831 : Entry := ⟨Dict.k155,(.mul .one (.mul .one (.mul .one (.atom Dict.k155)))),fun _ _ => by code_refl⟩
def entry832 : Entry := ⟨Dict.k172,(.mul .one (.mul .one (.mul .one (.atom Dict.k172)))),fun _ _ => by code_refl⟩
def entry833 : Entry := ⟨Dict.k20,(.mul .one red2245),fun _ _ => by code_refl⟩
def entry834 : Entry := ⟨(.moment .h (.raw [3,1,1,1,1])),(.mul .one red11234),fun _ _ => by code_refl⟩
def entry835 : Entry := ⟨(.moment .h (.raw [3,1,1,1])),(.mul .one red11255),fun _ _ => by code_refl⟩
def entry836 : Entry := ⟨(.moment .h (.raw [3,1,1,2])),(.mul .one red11276),fun _ _ => by code_refl⟩
def entry837 : Entry := ⟨(.moment .h (.raw [3,1,1])),(.mul .one red2672),fun _ _ => by code_refl⟩
def entry838 : Entry := ⟨(.moment .h (.raw [3,1,2])),(.mul .one red11315),fun _ _ => by code_refl⟩
def entry839 : Entry := ⟨(.moment .h (.raw [3,1,3])),(.mul .one red11328),fun _ _ => by code_refl⟩
def entry840 : Entry := ⟨(.moment .h (.raw [3,1])),(.mul .one red2627),fun _ _ => by code_refl⟩
def entry841 : Entry := ⟨(.moment .h (.raw [3,2,2])),(.mul .one red11360),fun _ _ => by code_refl⟩
def entry842 : Entry := ⟨(.moment .h (.raw [3,2])),(.mul .one red2282),fun _ _ => by code_refl⟩
def red11385 : Term Key := (.mul .one (.mul .one (.atom Dict.k39)))
def entry843 : Entry := ⟨Dict.k39,(.mul .one red11385),fun _ _ => by code_refl⟩
def red11389 : Term Key := (.mul .one (.mul .one (.atom Dict.k159)))
def entry844 : Entry := ⟨Dict.k159,(.mul .one red11389),fun _ _ => by code_refl⟩
def entry845 : Entry := ⟨Dict.k182,(.mul .one (.mul .one (.mul .one (.atom Dict.k182)))),fun _ _ => by code_refl⟩
def entry846 : Entry := ⟨Dict.k21,(.mul .one red2589),fun _ _ => by code_refl⟩
def entry847 : Entry := ⟨(.moment .h (.raw [4,1,1,1,1])),(.mul .one red11238),fun _ _ => by code_refl⟩
def entry848 : Entry := ⟨(.moment .h (.raw [4,1,1,1])),(.mul .one red11259),fun _ _ => by code_refl⟩
def entry849 : Entry := ⟨(.moment .h (.raw [4,1,1,2])),(.mul .one red11280),fun _ _ => by code_refl⟩
def entry850 : Entry := ⟨(.moment .h (.raw [4,1,1])),(.mul .one red11290),fun _ _ => by code_refl⟩
def entry851 : Entry := ⟨(.moment .h (.raw [4,1,2])),(.mul .one red11319),fun _ _ => by code_refl⟩
def entry852 : Entry := ⟨(.moment .h (.raw [4,1,3])),(.mul .one red11332),fun _ _ => by code_refl⟩
def entry853 : Entry := ⟨(.moment .h (.raw [4,1])),(.mul .one red11335),fun _ _ => by code_refl⟩
def entry854 : Entry := ⟨(.moment .h (.raw [4,2,2])),(.mul .one red11364),fun _ _ => by code_refl⟩
def entry855 : Entry := ⟨(.moment .h (.raw [4,2])),(.mul .one red11374),fun _ _ => by code_refl⟩
def entry856 : Entry := ⟨(.moment .h (.raw [4,3])),(.mul .one red11389),fun _ _ => by code_refl⟩
def red11398 : Term Key := (.mul .one (.mul .one (.atom Dict.k187)))
def entry857 : Entry := ⟨Dict.k187,(.mul .one red11398),fun _ _ => by code_refl⟩
def red11400 : Term Key := (.mul .one (.mul .one (.atom Dict.k32)))
def entry858 : Entry := ⟨Dict.k32,(.mul .one red11400),fun _ _ => by code_refl⟩
def entry859 : Entry := ⟨Dict.k37,(.mul .one (.mul .one (.mul .one (.atom Dict.k37)))),fun _ _ => by code_refl⟩
def entry860 : Entry := ⟨Dict.k40,(.mul .one (.mul .one (.mul .one (.atom Dict.k40)))),fun _ _ => by code_refl⟩
def entry861 : Entry := ⟨Dict.k149,(.mul .one (.mul .one (.mul .one (.atom Dict.k149)))),fun _ _ => by code_refl⟩
def entry862 : Entry := ⟨Dict.k165,(.mul .one (.mul .one (.mul .one (.atom Dict.k165)))),fun _ _ => by code_refl⟩
def entry863 : Entry := ⟨(.moment .h (.raw [])),(.mul .one (.mul .one (.mul .one red2310))),fun _ _ => by code_refl⟩
def red11417 : Term Key := (.mul .one (.mul .one (.atom Dict.k7)))
def entry864 : Entry := ⟨(.moment .h (.square .J .J)),(.mul .one red11417),fun _ _ => by code_refl⟩
def red11421 : Term Key := (.mul .one (.mul .one (.atom Dict.k10)))
def entry865 : Entry := ⟨(.moment .h (.square .J .U)),(.mul .one red11421),fun _ _ => by code_refl⟩
def entry866 : Entry := ⟨(.moment .h (.square .U .J)),(.mul .one red11421),fun _ _ => by code_refl⟩
def red11425 : Term Key := (.mul .one (.mul .one (.atom Dict.k13)))
def entry867 : Entry := ⟨(.moment .h (.square .U .U)),(.mul .one red11425),fun _ _ => by code_refl⟩
def entry868 : Entry := ⟨(.moment .p (.field .J [1])),(.mul .one (.mul .one red3338)),fun _ _ => by code_refl⟩
def entry869 : Entry := ⟨(.moment .p (.field .J [2])),(.mul .one (.mul .one red3360)),fun _ _ => by code_refl⟩
def entry870 : Entry := ⟨(.moment .p (.field .J [3])),(.mul .one (.mul .one red3370)),fun _ _ => by code_refl⟩
def entry871 : Entry := ⟨(.moment .p (.raw [1])),(.mul .one (.mul .one red2212)),fun _ _ => by code_refl⟩
def entry872 : Entry := ⟨(.moment .p (.raw [2])),(.mul .one (.mul .one red2208)),fun _ _ => by code_refl⟩
def red11434 : Term Key := (.mul .one (.mul .one (.atom Dict.k8)))
def entry873 : Entry := ⟨(.moment .p (.square .J .J)),(.mul .one (.add (.add red11417 red11434) red11008)),fun _ _ => by code_refl⟩
def red11440 : Term Key := (.mul .one (.mul .one (.atom Dict.k11)))
def entry874 : Entry := ⟨(.moment .p (.square .U .J)),(.mul .one (.add (.add red11421 red11440) red11012)),fun _ _ => by code_refl⟩
def red11446 : Term Key := (.mul .one (.mul .one (.atom Dict.k14)))
def entry875 : Entry := ⟨(.moment .p (.square .U .U)),(.mul .one (.add (.add red11425 red11446) red11016)),fun _ _ => by code_refl⟩
def red11453 : Term Key := (.div (.pow (.neg .one) 0) (.arg (.name .r)))
def red11456 : Term Key := (.div (.pow (.neg .one) 1) (.arg (.name .r)))
def red11457 : Term Key := (.mul red11456 (.mul .one red3248))
def red11459 : Term Key := (.div (.pow (.neg .one) 2) (.arg (.name .r)))
def red11460 : Term Key := (.mul red11459 (.mul .one red3286))
def red11462 : Term Key := (.div (.pow (.neg .one) 3) (.arg (.name .r)))
def red11463 : Term Key := (.mul red11462 (.mul .one red3324))
def red11465 : Term Key := (.div (.pow (.neg .one) 4) (.arg (.name .r)))
def entry876 : Entry := ⟨(.moment .q (.field .J [1,1,1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3248)) (.add red11457 (.add red11457 (.add red11460 (.add red11457 (.add red11460 (.add red11460 (.add red11463 (.add red11457 (.add red11460 (.add red11460 (.add red11463 (.add red11460 (.add red11463 (.add red11463 (.add (.mul red11465 (.mul .one red3380)) .zero)))))))))))))))) red11092)),fun _ _ => by code_refl⟩
def red11487 : Term Key := (.mul red11456 (.mul .one red3276))
def red11488 : Term Key := (.mul red11459 (.mul .one red3314))
def entry877 : Entry := ⟨(.moment .q (.field .J [1,1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3276)) (.add red11487 (.add red11487 (.add red11488 (.add red11487 (.add red11488 (.add red11488 (.add (.mul red11462 (.mul .one red3370)) .zero)))))))) red11096)),fun _ _ => by code_refl⟩
def red11502 : Term Key := (.mul red11456 (.mul .one red3286))
def red11503 : Term Key := (.mul red11459 (.mul .one red3324))
def entry878 : Entry := ⟨(.moment .q (.field .J [1,1,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3286)) (.add red11502 (.add red11502 (.add red11503 (.add red11502 (.add red11503 (.add (.mul red11459 (.mul .one red3350)) (.add (.mul red11462 (.mul .one red3380)) .zero)))))))) red11100)),fun _ _ => by code_refl⟩
def red11518 : Term Key := (.mul red11456 (.mul .one red3304))
def entry879 : Entry := ⟨(.moment .q (.field .J [1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3304)) (.add red11518 (.add red11518 (.add (.mul red11459 (.mul .one red3360)) .zero)))) red11104)),fun _ _ => by code_refl⟩
def red11528 : Term Key := (.mul red11456 (.mul .one red3314))
def entry880 : Entry := ⟨(.moment .q (.field .J [1,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3314)) (.add red11528 (.add red11528 (.add (.mul red11459 (.mul .one red3370)) .zero)))) red11108)),fun _ _ => by code_refl⟩
def red11538 : Term Key := (.mul red11456 (.mul .one red3324))
def red11540 : Term Key := (.add (.mul red11459 (.mul .one red3380)) .zero)
def entry881 : Entry := ⟨(.moment .q (.field .J [1,3])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3324)) (.add red11538 (.add red11538 red11540))) red11112)),fun _ _ => by code_refl⟩
def entry882 : Entry := ⟨(.moment .q (.field .J [1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3338)) (.add (.mul red11456 (.mul .one red3338)) .zero)) red11116)),fun _ _ => by code_refl⟩
def red11555 : Term Key := (.mul red11456 (.mul .one red3350))
def entry883 : Entry := ⟨(.moment .q (.field .J [2,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3350)) (.add red11555 (.add red11555 red11540))) red11120)),fun _ _ => by code_refl⟩
def entry884 : Entry := ⟨(.moment .q (.field .J [2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3360)) (.add (.mul red11456 (.mul .one red3360)) .zero)) red11124)),fun _ _ => by code_refl⟩
def entry885 : Entry := ⟨(.moment .q (.field .J [3])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3370)) (.add (.mul red11456 (.mul .one red3370)) .zero)) red11128)),fun _ _ => by code_refl⟩
def entry886 : Entry := ⟨(.moment .q (.field .J [4])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3380)) (.add (.mul red11456 (.mul .one red3380)) .zero)) red11132)),fun _ _ => by code_refl⟩
def entry887 : Entry := ⟨(.moment .q (.field .J [])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3395)) .zero) red11134)),fun _ _ => by code_refl⟩
def red11589 : Term Key := (.mul red11456 (.mul .one red3605))
def red11590 : Term Key := (.mul red11459 (.mul .one red3638))
def red11591 : Term Key := (.mul red11462 (.mul .one red3678))
def entry888 : Entry := ⟨(.moment .q (.field .U [1,1,1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3605)) (.add red11589 (.add red11589 (.add red11590 (.add red11589 (.add red11590 (.add red11590 (.add red11591 (.add red11589 (.add red11590 (.add red11590 (.add red11591 (.add red11590 (.add red11591 (.add red11591 (.add (.mul red11465 (.mul .one red3741)) .zero)))))))))))))))) red11138)),fun _ _ => by code_refl⟩
def red11613 : Term Key := (.mul red11456 (.mul .one red3626))
def red11614 : Term Key := (.mul red11459 (.mul .one red3666))
def entry889 : Entry := ⟨(.moment .q (.field .U [1,1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3626)) (.add red11613 (.add red11613 (.add red11614 (.add red11613 (.add red11614 (.add red11614 (.add (.mul red11462 (.mul .one red3729)) .zero)))))))) red11142)),fun _ _ => by code_refl⟩
def red11628 : Term Key := (.mul red11456 (.mul .one red3638))
def red11629 : Term Key := (.mul red11459 (.mul .one red3678))
def entry890 : Entry := ⟨(.moment .q (.field .U [1,1,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3638)) (.add red11628 (.add red11628 (.add red11629 (.add red11628 (.add red11629 (.add (.mul red11459 (.mul .one red3705)) (.add (.mul red11462 (.mul .one red3741)) .zero)))))))) red11146)),fun _ _ => by code_refl⟩
def red11644 : Term Key := (.mul red11456 (.mul .one red3654))
def entry891 : Entry := ⟨(.moment .q (.field .U [1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3654)) (.add red11644 (.add red11644 (.add (.mul red11459 (.mul .one red3717)) .zero)))) red11150)),fun _ _ => by code_refl⟩
def red11654 : Term Key := (.mul red11456 (.mul .one red3666))
def entry892 : Entry := ⟨(.moment .q (.field .U [1,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3666)) (.add red11654 (.add red11654 (.add (.mul red11459 (.mul .one red3729)) .zero)))) red11154)),fun _ _ => by code_refl⟩
def red11664 : Term Key := (.mul red11456 (.mul .one red3678))
def red11666 : Term Key := (.add (.mul red11459 (.mul .one red3741)) .zero)
def entry893 : Entry := ⟨(.moment .q (.field .U [1,3])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3678)) (.add red11664 (.add red11664 red11666))) red11158)),fun _ _ => by code_refl⟩
def entry894 : Entry := ⟨(.moment .q (.field .U [1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3692)) (.add (.mul red11456 (.mul .one red3692)) .zero)) red11162)),fun _ _ => by code_refl⟩
def red11681 : Term Key := (.mul red11456 (.mul .one red3705))
def entry895 : Entry := ⟨(.moment .q (.field .U [2,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3705)) (.add red11681 (.add red11681 red11666))) red11166)),fun _ _ => by code_refl⟩
def entry896 : Entry := ⟨(.moment .q (.field .U [2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3717)) (.add (.mul red11456 (.mul .one red3717)) .zero)) red11170)),fun _ _ => by code_refl⟩
def entry897 : Entry := ⟨(.moment .q (.field .U [3])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3729)) (.add (.mul red11456 (.mul .one red3729)) .zero)) red11174)),fun _ _ => by code_refl⟩
def entry898 : Entry := ⟨(.moment .q (.field .U [4])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3741)) (.add (.mul red11456 (.mul .one red3741)) .zero)) red11178)),fun _ _ => by code_refl⟩
def entry899 : Entry := ⟨(.moment .q (.field .U [])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3755)) .zero) red11180)),fun _ _ => by code_refl⟩
def red11717 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4840)
def red11718 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4814)
def red11719 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4771)
def red11720 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4687)
def red11721 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4533)
def red11722 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4255)
def red11725 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4799)
def red11726 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4756)
def red11727 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4672)
def red11728 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4518)
def red11729 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4240)
def red11730 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4788)
def red11731 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4744)
def red11732 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4660)
def red11733 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4506)
def red11734 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4228)
def red11735 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4723)
def red11736 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4638)
def red11737 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4484)

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup10

/- Erdos1020General/CodeLookup11.lean -/
section FileCodeLookup11
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red11738 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4206)
def red11739 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4602)
def red11740 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4448)
def red11741 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4170)
def red11742 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4379)
def red11743 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4101)
def red11744 : Term Key := (.mul (.arg (.prob .all .prev 6)) red3977)
def red11747 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4732)
def red11748 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4648)
def red11749 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4494)
def red11750 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4216)
def red11751 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4710)
def red11752 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4625)
def red11753 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4471)
def red11754 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4193)
def red11755 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4589)
def red11756 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4435)
def red11757 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4157)
def red11758 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4366)
def red11759 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4088)
def red11760 : Term Key := (.mul (.arg (.prob .all .prev 5)) red3964)
def red11761 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4701)
def red11762 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4616)
def red11763 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4462)
def red11764 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4184)
def red11765 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4579)
def red11766 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4425)
def red11767 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4147)
def red11768 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4356)
def red11769 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4078)
def red11770 : Term Key := (.mul (.arg (.prob .all .prev 5)) red3954)
def red11771 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4562)
def red11772 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4408)
def red11773 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4130)
def red11774 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4338)
def red11775 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4060)
def red11776 : Term Key := (.mul (.arg (.prob .all .prev 5)) red3936)
def red11777 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4309)
def red11778 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4031)
def red11779 : Term Key := (.mul (.arg (.prob .all .prev 5)) red3907)
def red11780 : Term Key := (.mul (.arg (.prob .all .prev 5)) red3857)
def red11783 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4606)
def red11784 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4452)
def red11785 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4174)
def red11786 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4569)
def red11787 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4415)
def red11788 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4137)
def red11789 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4346)
def red11790 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4068)
def red11791 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3944)
def red11792 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4551)
def red11793 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4397)
def red11794 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4119)
def red11795 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4327)
def red11796 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4049)
def red11797 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3925)
def red11798 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4298)
def red11799 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4020)
def red11800 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3896)
def red11801 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3846)
def red11802 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4544)
def red11803 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4390)
def red11804 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4112)
def red11805 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4320)
def red11806 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4042)
def red11807 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3918)
def red11808 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4290)
def red11809 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4012)
def red11810 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3888)
def red11811 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3838)
def red11812 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4277)
def red11813 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3999)
def red11814 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3877)
def red11815 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3825)
def red11816 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3803)
def red11819 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4382)
def red11820 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4104)
def red11821 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4312)
def red11822 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4034)
def red11823 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3910)
def red11824 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4282)
def red11825 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4004)
def red11826 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3880)
def red11827 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3830)
def red11828 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4268)
def red11829 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3990)
def red11830 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3868)
def red11831 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3816)
def red11832 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3794)
def red11833 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4263)
def red11834 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3985)
def red11835 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3865)
def red11836 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3811)
def red11837 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3789)
def red11838 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3781)
def red11841 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3979)
def red11842 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3859)
def red11843 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3805)
def red11844 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3783)
def red11845 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3774)
def red11846 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3772)
def red11849 : Term Key := (.add (.mul (.arg (.prob .all .prev 1)) red3765) .zero)
def red11853 : Term Key := (.add red11838 (.add red11845 (.add red11846 (.add red11846 red11849))))
def red11863 : Term Key := (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11837 (.add red11844 (.add red11845 (.add red11838 (.add red11845 (.add red11846 red11853))))))))))
def red11886 : Term Key := (.add red11832 (.add red11837 (.add red11838 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11837 (.add red11844 (.add red11845 (.add red11838 (.add red11845 (.add red11846 red11863)))))))))))))))))))))))
def red11900 : Term Key := (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11816 red11886))))))))))))))
def red11923 : Term Key := (.add red11832 (.add red11837 (.add red11838 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11837 (.add red11844 (.add red11845 (.add red11838 (.add red11845 (.add red11846 red11900)))))))))))))))))))))))
def red11946 : Term Key := (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11816 red11923)))))))))))))))))))))))
def red11969 : Term Key := (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 (.add red11815 red11946)))))))))))))))))))))))
def red11992 : Term Key := (.add red11837 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 red11969)))))))))))))))))))))))
def red12015 : Term Key := (.add red11826 (.add red11830 (.add red11831 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 red11992)))))))))))))))))))))))
def red12038 : Term Key := (.add red11807 (.add red11810 (.add red11811 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11810 red12015)))))))))))))))))))))))
def red12051 : Term Key := (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11776 (.add red11797 red12038)))))))))))))
def red12074 : Term Key := (.add red11832 (.add red11837 (.add red11838 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11837 (.add red11844 (.add red11845 (.add red11838 (.add red11845 (.add red11846 red12051)))))))))))))))))))))))
def red12097 : Term Key := (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11816 red12074)))))))))))))))))))))))
def red12120 : Term Key := (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 (.add red11815 red12097)))))))))))))))))))))))
def red12143 : Term Key := (.add red11837 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 red12120)))))))))))))))))))))))
def red12166 : Term Key := (.add red11826 (.add red11830 (.add red11831 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 red12143)))))))))))))))))))))))
def red12189 : Term Key := (.add red11807 (.add red11810 (.add red11811 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11810 red12166)))))))))))))))))))))))
def red12212 : Term Key := (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11776 (.add red11797 red12189)))))))))))))))))))))))
def red12235 : Term Key := (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 red12212)))))))))))))))))))))))
def red12258 : Term Key := (.add red11829 (.add red11834 (.add red11835 (.add red11834 (.add red11841 (.add red11842 (.add red11835 (.add red11842 (.add red11843 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 (.add red11779 (.add red11800 (.add red11810 (.add red11814 red12235)))))))))))))))))))))))
def red12281 : Term Key := (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11813 red12258)))))))))))))))))))))))
def red12304 : Term Key := (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 red12281)))))))))))))))))))))))
def red12327 : Term Key := (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 red12304)))))))))))))))))))))))
def red12350 : Term Key := (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 red12327)))))))))))))))))))))))
def red12373 : Term Key := (.add red11831 (.add red11836 (.add red11837 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11743 (.add red11759 (.add red11769 red12350)))))))))))))))))))))))
def red12396 : Term Key := (.add red11827 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 red12373)))))))))))))))))))))))
def red12419 : Term Key := (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11807 (.add red11823 (.add red11826 red12396)))))))))))))))))))))))
def red12442 : Term Key := (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 red12419)))))))))))))))))))))))
def red12465 : Term Key := (.add red11831 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 red12442)))))))))))))))))))))))
def red12488 : Term Key := (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 red12465)))))))))))))))))))))))
def red12511 : Term Key := (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 red12488)))))))))))))))))))))))
def red12534 : Term Key := (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11810 (.add red11826 (.add red11830 (.add red11831 red12511)))))))))))))))))))))))
def red12557 : Term Key := (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11804 (.add red11820 (.add red11822 (.add red11823 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 red12534)))))))))))))))))))))))
def red12580 : Term Key := (.add red11775 (.add red11776 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11773 red12557)))))))))))))))))))))))
def red12603 : Term Key := (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11741 (.add red11757 (.add red11767 (.add red11773 red12580)))))))))))))))))))))))
def red12626 : Term Key := (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11770 red12603)))))))))))))))))))))))
def red12649 : Term Key := (.add red11804 (.add red11806 (.add red11807 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 red12626)))))))))))))))))))))))
def red12672 : Term Key := (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11773 (.add red11794 red12649)))))))))))))))))))))))
def red12695 : Term Key := (.add red11779 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11764 (.add red11785 (.add red11788 (.add red11790 (.add red11791 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 red12672)))))))))))))))))))))))
def red12718 : Term Key := (.add red11734 (.add red11750 (.add red11754 (.add red11757 (.add red11759 (.add red11760 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 red12695)))))))))))))))))))))))
def red12725 : Term Key := (.add red11722 (.add red11729 (.add red11734 (.add red11738 (.add red11741 (.add red11743 (.add red11744 red12718)))))))
def red12748 : Term Key := (.add red11832 (.add red11837 (.add red11838 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11837 (.add red11844 (.add red11845 (.add red11838 (.add red11845 (.add red11846 red12725)))))))))))))))))))))))
def red12771 : Term Key := (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11816 red12748)))))))))))))))))))))))
def red12794 : Term Key := (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 (.add red11815 red12771)))))))))))))))))))))))
def red12817 : Term Key := (.add red11837 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 red12794)))))))))))))))))))))))
def red12840 : Term Key := (.add red11826 (.add red11830 (.add red11831 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 red12817)))))))))))))))))))))))
def red12863 : Term Key := (.add red11807 (.add red11810 (.add red11811 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11810 red12840)))))))))))))))))))))))
def red12886 : Term Key := (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11776 (.add red11797 red12863)))))))))))))))))))))))
def red12909 : Term Key := (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 red12886)))))))))))))))))))))))
def red12932 : Term Key := (.add red11829 (.add red11834 (.add red11835 (.add red11834 (.add red11841 (.add red11842 (.add red11835 (.add red11842 (.add red11843 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 (.add red11779 (.add red11800 (.add red11810 (.add red11814 red12909)))))))))))))))))))))))
def red12955 : Term Key := (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11813 red12932)))))))))))))))))))))))
def red12978 : Term Key := (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 red12955)))))))))))))))))))))))
def red13001 : Term Key := (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 red12978)))))))))))))))))))))))
def red13024 : Term Key := (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 red13001)))))))))))))))))))))))
def red13047 : Term Key := (.add red11831 (.add red11836 (.add red11837 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11743 (.add red11759 (.add red11769 red13024)))))))))))))))))))))))
def red13070 : Term Key := (.add red11827 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 red13047)))))))))))))))))))))))
def red13093 : Term Key := (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11807 (.add red11823 (.add red11826 red13070)))))))))))))))))))))))
def red13116 : Term Key := (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 red13093)))))))))))))))))))))))
def red13139 : Term Key := (.add red11831 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 red13116)))))))))))))))))))))))
def red13162 : Term Key := (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 red13139)))))))))))))))))))))))
def red13185 : Term Key := (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 red13162)))))))))))))))))))))))
def red13208 : Term Key := (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11810 (.add red11826 (.add red11830 (.add red11831 red13185)))))))))))))))))))))))
def red13231 : Term Key := (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11804 (.add red11820 (.add red11822 (.add red11823 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 red13208)))))))))))))))))))))))
def red13254 : Term Key := (.add red11775 (.add red11776 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11773 red13231)))))))))))))))))))))))
def red13277 : Term Key := (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11741 (.add red11757 (.add red11767 (.add red11773 red13254)))))))))))))))))))))))
def red13300 : Term Key := (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11770 red13277)))))))))))))))))))))))
def red13323 : Term Key := (.add red11804 (.add red11806 (.add red11807 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 red13300)))))))))))))))))))))))
def red13346 : Term Key := (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11773 (.add red11794 red13323)))))))))))))))))))))))
def red13369 : Term Key := (.add red11779 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11764 (.add red11785 (.add red11788 (.add red11790 (.add red11791 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 red13346)))))))))))))))))))))))
def red13392 : Term Key := (.add red11734 (.add red11750 (.add red11754 (.add red11757 (.add red11759 (.add red11760 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 red13369)))))))))))))))))))))))
def red13415 : Term Key := (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 (.add red11722 (.add red11729 (.add red11734 (.add red11738 (.add red11741 (.add red11743 (.add red11744 red13392)))))))))))))))))))))))
def red13438 : Term Key := (.add red11843 (.add red11844 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11814 (.add red11830 (.add red11835 (.add red11836 red13415)))))))))))))))))))))))
def red13461 : Term Key := (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11834 (.add red11841 (.add red11842 (.add red11835 (.add red11842 (.add red11843 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 red13438)))))))))))))))))))))))
def red13484 : Term Key := (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 red13461)))))))))))))))))))))))
def red13507 : Term Key := (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 red13484)))))))))))))))))))))))
def red13530 : Term Key := (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 red13507)))))))))))))))))))))))
def red13553 : Term Key := (.add red11836 (.add red11843 (.add red11844 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 red13530)))))))))))))))))))))))
def red13576 : Term Key := (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11834 (.add red11841 (.add red11842 (.add red11835 (.add red11842 (.add red11843 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 red13553)))))))))))))))))))))))
def red13599 : Term Key := (.add red11841 (.add red11842 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11834 (.add red11841 (.add red11842 (.add red11835 (.add red11842 (.add red11843 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 red13576)))))))))))))))))))))))
def red13620 : Term Key := (.add red11813 (.add red11808 (.add red11824 (.add red11828 (.add red11829 (.add red11812 (.add red11828 (.add red11833 (.add red11834 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11812 (.add red11828 (.add red11833 (.add red11834 (.add red11833 (.add (.mul (.arg (.prob .all .prev 2)) red4257) (.add red11841 (.add red11834 red13599)))))))))))))))))))))
def red13643 : Term Key := (.add red11834 (.add red11835 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11777 (.add red11798 (.add red11808 (.add red11812 red13620)))))))))))))))))))))))
def red13666 : Term Key := (.add red11808 (.add red11824 (.add red11828 (.add red11829 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11777 (.add red11798 (.add red11808 (.add red11812 (.add red11813 (.add red11808 (.add red11824 (.add red11828 (.add red11829 (.add red11812 (.add red11828 (.add red11833 (.add red11834 (.add red11813 (.add red11829 red13643)))))))))))))))))))))))
def red13689 : Term Key := (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11777 (.add red11798 (.add red11808 (.add red11812 (.add red11813 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11805 (.add red11821 (.add red11824 (.add red11825 red13666)))))))))))))))))))))))
def red13712 : Term Key := (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11742 (.add red11758 (.add red11768 (.add red11774 (.add red11777 (.add red11778 (.add red11768 (.add red11789 (.add red11795 (.add red11798 (.add red11799 (.add red11774 red13689)))))))))))))))))))))))
def red13735 : Term Key := (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 red13712)))))))))))))))))))))))
def red13758 : Term Key := (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 red13735)))))))))))))))))))))))
def red13781 : Term Key := (.add red11830 (.add red11835 (.add red11836 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 red13758)))))))))))))))))))))))
def red13804 : Term Key := (.add red11829 (.add red11812 (.add red11828 (.add red11833 (.add red11834 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 red13781)))))))))))))))))))))))
def red13827 : Term Key := (.add red11805 (.add red11808 (.add red11809 (.add red11805 (.add red11821 (.add red11824 (.add red11825 (.add red11808 (.add red11824 (.add red11828 (.add red11829 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11777 (.add red11798 (.add red11808 (.add red11812 (.add red11813 (.add red11808 (.add red11824 (.add red11828 red13804)))))))))))))))))))))))
def red13850 : Term Key := (.add red11778 (.add red11768 (.add red11789 (.add red11795 (.add red11798 (.add red11799 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11777 (.add red11798 (.add red11808 (.add red11812 (.add red11813 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11774 (.add red11795 red13827)))))))))))))))))))))))
def red13873 : Term Key := (.add red11830 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11742 (.add red11758 (.add red11768 (.add red11774 (.add red11777 red13850)))))))))))))))))))))))
def red13896 : Term Key := (.add red11821 (.add red11824 (.add red11825 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11805 (.add red11821 (.add red11824 (.add red11825 (.add red11808 (.add red11824 (.add red11828 (.add red11829 (.add red11809 (.add red11825 (.add red11829 red13873)))))))))))))))))))))))
def red13919 : Term Key := (.add red11803 (.add red11805 (.add red11806 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11803 (.add red11819 (.add red11821 (.add red11822 (.add red11805 red13896)))))))))))))))))))))))
def red13942 : Term Key := (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11772 (.add red11793 red13919)))))))))))))))))))))))
def red13965 : Term Key := (.add red11812 (.add red11813 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 red13942)))))))))))))))))))))))
def red13988 : Term Key := (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11742 (.add red11758 (.add red11768 (.add red11774 (.add red11777 (.add red11778 (.add red11768 (.add red11789 (.add red11795 (.add red11798 (.add red11799 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11777 (.add red11798 (.add red11808 red13965)))))))))))))))))))))))
def red14011 : Term Key := (.add red11800 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11775 red13988)))))))))))))))))))))))
def red14034 : Term Key := (.add red11763 (.add red11766 (.add red11768 (.add red11769 (.add red11763 (.add red11784 (.add red11787 (.add red11789 (.add red11790 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11768 (.add red11789 (.add red11795 (.add red11798 (.add red11799 (.add red11769 (.add red11790 (.add red11796 (.add red11799 red14011)))))))))))))))))))))))
def red14057 : Term Key := (.add red11766 (.add red11768 (.add red11769 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11742 (.add red11758 (.add red11768 (.add red11774 (.add red11777 (.add red11778 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11737 (.add red11753 red14034)))))))))))))))))))))))
def red14080 : Term Key := (.add red11831 (.add red11836 (.add red11837 (.add red11816 (.add red11832 (.add red11837 (.add red11838 (.add red11721 (.add red11728 (.add red11733 (.add red11737 (.add red11740 (.add red11742 (.add red11743 (.add red11733 (.add red11749 (.add red11753 (.add red11756 (.add red11758 (.add red11759 (.add red11737 (.add red11753 (.add red11763 red14057)))))))))))))))))))))))
def red14103 : Term Key := (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11815 red14080)))))))))))))))))))))))
def red14126 : Term Key := (.add red11815 (.add red11816 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11779 (.add red11800 (.add red11810 (.add red11814 red14103)))))))))))))))))))))))
def red14149 : Term Key := (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11780 (.add red11801 (.add red11811 red14126)))))))))))))))))))))))
def red14172 : Term Key := (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11744 red14149)))))))))))))))))))))))
def red14195 : Term Key := (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 red14172)))))))))))))))))))))))
def red14218 : Term Key := (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 red14195)))))))))))))))))))))))
def red14241 : Term Key := (.add red11810 (.add red11811 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 red14218)))))))))))))))))))))))
def red14264 : Term Key := (.add red11823 (.add red11826 (.add red11827 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11776 (.add red11797 (.add red11807 red14241)))))))))))))))))))))))
def red14287 : Term Key := (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11804 (.add red11820 (.add red11822 (.add red11823 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11807 red14264)))))))))))))))))))))))
def red14310 : Term Key := (.add red11815 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11775 red14287)))))))))))))))))))))))
def red14333 : Term Key := (.add red11810 (.add red11814 (.add red11815 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11779 (.add red11800 (.add red11810 (.add red11814 red14310)))))))))))))))))))))))
def red14356 : Term Key := (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 red14333)))))))))))))))))))))))
def red14379 : Term Key := (.add red11773 (.add red11775 (.add red11776 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 red14356)))))))))))))))))))))))
def red14402 : Term Key := (.add red11764 (.add red11785 (.add red11788 (.add red11790 (.add red11791 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11741 (.add red11757 (.add red11767 red14379)))))))))))))))))))))))
def red14425 : Term Key := (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 red14402)))))))))))))))))))))))
def red14448 : Term Key := (.add red11831 (.add red11836 (.add red11837 (.add red11722 (.add red11729 (.add red11734 (.add red11738 (.add red11741 (.add red11743 (.add red11744 (.add red11734 (.add red11750 (.add red11754 (.add red11757 (.add red11759 (.add red11760 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11741 red14425)))))))))))))))))))))))
def red14471 : Term Key := (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 red14448)))))))))))))))))))))))
def red14494 : Term Key := (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 red14471)))))))))))))))))))))))
def red14517 : Term Key := (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11775 (.add red11796 red14494)))))))))))))))))))))))
def red14540 : Term Key := (.add red11835 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 red14517)))))))))))))))))))))))
def red14563 : Term Key := (.add red11824 (.add red11828 (.add red11829 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11777 (.add red11798 (.add red11808 (.add red11812 (.add red11813 (.add red11808 (.add red11824 (.add red11828 (.add red11829 (.add red11812 (.add red11828 (.add red11833 (.add red11834 (.add red11813 (.add red11829 (.add red11834 red14540)))))))))))))))))))))))
def red14586 : Term Key := (.add red11805 (.add red11808 (.add red11809 (.add red11777 (.add red11798 (.add red11808 (.add red11812 (.add red11813 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11805 (.add red11821 (.add red11824 (.add red11825 (.add red11808 red14563)))))))))))))))))))))))
def red14609 : Term Key := (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11742 (.add red11758 (.add red11768 (.add red11774 (.add red11777 (.add red11778 (.add red11768 (.add red11789 (.add red11795 (.add red11798 (.add red11799 (.add red11774 (.add red11795 red14586)))))))))))))))))))))))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup11

/- Erdos1020General/CodeLookup12.lean -/
section FileCodeLookup12
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red14632 : Term Key := (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11805 (.add red11821 (.add red11824 (.add red11825 (.add red11808 (.add red11824 (.add red11828 (.add red11829 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 red14609)))))))))))))))))))))))
def red14655 : Term Key := (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11803 (.add red11819 (.add red11821 (.add red11822 (.add red11805 (.add red11821 (.add red11824 (.add red11825 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11774 red14632)))))))))))))))))))))))
def red14678 : Term Key := (.add red11814 (.add red11815 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 red14655)))))))))))))))))))))))
def red14701 : Term Key := (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 red14678)))))))))))))))))))))))
def red14724 : Term Key := (.add red11777 (.add red11778 (.add red11768 (.add red11789 (.add red11795 (.add red11798 (.add red11799 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11777 (.add red11798 (.add red11808 (.add red11812 (.add red11813 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11743 red14701)))))))))))))))))))))))
def red14747 : Term Key := (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11742 (.add red11758 (.add red11768 (.add red11774 red14724)))))))))))))))))))))))
def red14770 : Term Key := (.add red11790 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11768 (.add red11789 (.add red11795 (.add red11798 (.add red11799 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11766 red14747)))))))))))))))))))))))
def red14793 : Term Key := (.add red11775 (.add red11742 (.add red11758 (.add red11768 (.add red11774 (.add red11777 (.add red11778 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11737 (.add red11753 (.add red11763 (.add red11766 (.add red11768 (.add red11769 (.add red11763 (.add red11784 (.add red11787 (.add red11789 red14770)))))))))))))))))))))))
def red14816 : Term Key := (.add red11728 (.add red11733 (.add red11737 (.add red11740 (.add red11742 (.add red11743 (.add red11733 (.add red11749 (.add red11753 (.add red11756 (.add red11758 (.add red11759 (.add red11737 (.add red11753 (.add red11763 (.add red11766 (.add red11768 (.add red11769 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 red14793)))))))))))))))))))))))
def red14839 : Term Key := (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11811 (.add red11827 (.add red11831 (.add red11832 (.add red11721 red14816)))))))))))))))))))))))
def red14862 : Term Key := (.add red11820 (.add red11822 (.add red11823 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 red14839)))))))))))))))))))))))
def red14885 : Term Key := (.add red11796 (.add red11797 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11804 red14862)))))))))))))))))))))))
def red14908 : Term Key := (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11767 (.add red11788 (.add red11794 red14885)))))))))))))))))))))))
def red14931 : Term Key := (.add red11822 (.add red11825 (.add red11826 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11805 (.add red11821 (.add red11824 (.add red11825 (.add red11808 (.add red11824 (.add red11828 (.add red11829 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11775 (.add red11796 (.add red11806 red14908)))))))))))))))))))))))
def red14954 : Term Key := (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11803 (.add red11819 (.add red11821 (.add red11822 (.add red11805 (.add red11821 (.add red11824 (.add red11825 (.add red11806 red14931)))))))))))))))))))))))
def red14977 : Term Key := (.add red11825 (.add red11826 (.add red11807 (.add red11823 (.add red11826 (.add red11827 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11774 red14954)))))))))))))))))))))))
def red15000 : Term Key := (.add red11803 (.add red11819 (.add red11821 (.add red11822 (.add red11805 (.add red11821 (.add red11824 (.add red11825 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11804 (.add red11820 (.add red11822 (.add red11823 (.add red11806 (.add red11822 red14977)))))))))))))))))))))))
def red15021 : Term Key := (.add red11792 (.add red11802 (.add red11803 (.add red11804 (.add red11802 (.add (.mul (.arg (.prob .all .prev 3)) red4536) (.add red11819 (.add red11820 (.add red11803 (.add red11819 (.add red11821 (.add red11822 (.add red11804 (.add red11820 (.add red11822 (.add red11823 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 red15000)))))))))))))))))))))
def red15044 : Term Key := (.add red11772 (.add red11773 (.add red11765 (.add red11786 (.add red11792 (.add red11793 (.add red11794 (.add red11771 (.add red11792 (.add red11802 (.add red11803 (.add red11804 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11771 red15021)))))))))))))))))))))))
def red15067 : Term Key := (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11739 (.add red11755 (.add red11765 (.add red11771 red15044)))))))))))))))))))))))
def red15090 : Term Key := (.add red11796 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11767 red15067)))))))))))))))))))))))
def red15113 : Term Key := (.add red11802 (.add red11803 (.add red11804 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11766 (.add red11787 (.add red11793 (.add red11795 red15090)))))))))))))))))))))))
def red15136 : Term Key := (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11739 (.add red11755 (.add red11765 (.add red11771 (.add red11772 (.add red11773 (.add red11765 (.add red11786 (.add red11792 (.add red11793 (.add red11794 (.add red11771 (.add red11792 red15113)))))))))))))))))))))))
def red15159 : Term Key := (.add red11775 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11736 (.add red11752 (.add red11762 (.add red11765 (.add red11766 (.add red11767 (.add red11762 (.add red11783 (.add red11786 (.add red11787 (.add red11788 (.add red11765 (.add red11786 (.add red11792 (.add red11793 (.add red11794 red15136)))))))))))))))))))))))
def red15182 : Term Key := (.add red11732 (.add red11748 (.add red11752 (.add red11755 (.add red11756 (.add red11757 (.add red11736 (.add red11752 (.add red11762 (.add red11765 (.add red11766 (.add red11767 (.add red11739 (.add red11755 (.add red11765 (.add red11771 (.add red11772 (.add red11773 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 red15159)))))))))))))))))))))))
def red15205 : Term Key := (.add red11801 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11780 (.add red11801 (.add red11811 (.add red11815 (.add red11816 (.add red11720 (.add red11727 (.add red11732 (.add red11736 (.add red11739 (.add red11740 (.add red11741 red15182)))))))))))))))))))))))
def red15228 : Term Key := (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11744 (.add red11760 (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11770 (.add red11791 (.add red11797 (.add red11800 red15205)))))))))))))))))))))))
def red15251 : Term Key := (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 red15228)))))))))))))))))))))))
def red15274 : Term Key := (.add red11799 (.add red11800 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 red15251)))))))))))))))))))))))
def red15297 : Term Key := (.add red11770 (.add red11776 (.add red11779 (.add red11780 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11764 (.add red11785 (.add red11788 (.add red11790 (.add red11791 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11769 (.add red11790 (.add red11796 red15274)))))))))))))))))))))))
def red15320 : Term Key := (.add red11757 (.add red11759 (.add red11760 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11744 (.add red11760 red15297)))))))))))))))))))))))
def red15343 : Term Key := (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11722 (.add red11729 (.add red11734 (.add red11738 (.add red11741 (.add red11743 (.add red11744 (.add red11734 (.add red11750 (.add red11754 red15320)))))))))))))))))))))))
def red15366 : Term Key := (.add red11777 (.add red11798 (.add red11808 (.add red11812 (.add red11813 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 red15343)))))))))))))))))))))))
def red15389 : Term Key := (.add red11808 (.add red11809 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11742 (.add red11758 (.add red11768 (.add red11774 (.add red11777 (.add red11778 (.add red11768 (.add red11789 (.add red11795 (.add red11798 (.add red11799 (.add red11774 (.add red11795 (.add red11805 (.add red11808 (.add red11809 red15366)))))))))))))))))))))))
def red15412 : Term Key := (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11774 (.add red11795 (.add red11805 red15389)))))))))))))))))))))))
def red15435 : Term Key := (.add red11779 (.add red11737 (.add red11753 (.add red11763 (.add red11766 (.add red11768 (.add red11769 (.add red11763 (.add red11784 (.add red11787 (.add red11789 (.add red11790 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11768 (.add red11789 (.add red11795 (.add red11798 (.add red11799 (.add red11769 red15412)))))))))))))))))))))))
def red15458 : Term Key := (.add red11737 (.add red11753 (.add red11763 (.add red11766 (.add red11768 (.add red11769 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11742 (.add red11758 (.add red11768 (.add red11774 (.add red11777 (.add red11778 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 red15435)))))))))))))))))))))))
def red15481 : Term Key := (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11776 (.add red11797 (.add red11807 (.add red11810 (.add red11811 (.add red11721 (.add red11728 (.add red11733 (.add red11737 (.add red11740 (.add red11742 (.add red11743 (.add red11733 (.add red11749 (.add red11753 (.add red11756 (.add red11758 (.add red11759 red15458)))))))))))))))))))))))
def red15504 : Term Key := (.add red11808 (.add red11809 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11773 (.add red11794 (.add red11804 (.add red11806 (.add red11807 red15481)))))))))))))))))))))))
def red15527 : Term Key := (.add red11794 (.add red11804 (.add red11806 (.add red11807 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11774 (.add red11795 (.add red11805 red15504)))))))))))))))))))))))
def red15550 : Term Key := (.add red11797 (.add red11739 (.add red11755 (.add red11765 (.add red11771 (.add red11772 (.add red11773 (.add red11765 (.add red11786 (.add red11792 (.add red11793 (.add red11794 (.add red11771 (.add red11792 (.add red11802 (.add red11803 (.add red11804 (.add red11772 (.add red11793 (.add red11803 (.add red11805 (.add red11806 (.add red11773 red15527)))))))))))))))))))))))
def red15573 : Term Key := (.add red11762 (.add red11765 (.add red11766 (.add red11767 (.add red11762 (.add red11783 (.add red11786 (.add red11787 (.add red11788 (.add red11765 (.add red11786 (.add red11792 (.add red11793 (.add red11794 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11767 (.add red11788 (.add red11794 (.add red11796 red15550)))))))))))))))))))))))
def red15596 : Term Key := (.add red11765 (.add red11766 (.add red11767 (.add red11739 (.add red11755 (.add red11765 (.add red11771 (.add red11772 (.add red11773 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11736 (.add red11752 red15573)))))))))))))))))))))))
def red15619 : Term Key := (.add red11799 (.add red11800 (.add red11770 (.add red11791 (.add red11797 (.add red11800 (.add red11801 (.add red11720 (.add red11727 (.add red11732 (.add red11736 (.add red11739 (.add red11740 (.add red11741 (.add red11732 (.add red11748 (.add red11752 (.add red11755 (.add red11756 (.add red11757 (.add red11736 (.add red11752 (.add red11762 red15596)))))))))))))))))))))))
def red15642 : Term Key := (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11764 (.add red11785 (.add red11788 (.add red11790 (.add red11791 (.add red11767 (.add red11788 (.add red11794 (.add red11796 (.add red11797 (.add red11769 (.add red11790 (.add red11796 red15619)))))))))))))))))))))))
def red15665 : Term Key := (.add red11797 (.add red11737 (.add red11753 (.add red11763 (.add red11766 (.add red11768 (.add red11769 (.add red11763 (.add red11784 (.add red11787 (.add red11789 (.add red11790 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11768 (.add red11789 (.add red11795 (.add red11798 (.add red11799 (.add red11769 red15642)))))))))))))))))))))))
def red15688 : Term Key := (.add red11762 (.add red11765 (.add red11766 (.add red11767 (.add red11762 (.add red11783 (.add red11786 (.add red11787 (.add red11788 (.add red11765 (.add red11786 (.add red11792 (.add red11793 (.add red11794 (.add red11766 (.add red11787 (.add red11793 (.add red11795 (.add red11796 (.add red11767 (.add red11788 (.add red11794 (.add red11796 red15665)))))))))))))))))))))))
def red15709 : Term Key := (.add (.mul (.arg (.prob .all .prev 4)) red4691) (.add red11783 (.add red11784 (.add red11785 (.add red11762 (.add red11783 (.add red11786 (.add red11787 (.add red11788 (.add red11763 (.add red11784 (.add red11787 (.add red11789 (.add red11790 (.add red11764 (.add red11785 (.add red11788 (.add red11790 (.add red11791 (.add red11736 (.add red11752 red15688)))))))))))))))))))))
def red15732 : Term Key := (.add red11762 (.add red11765 (.add red11766 (.add red11767 (.add red11737 (.add red11753 (.add red11763 (.add red11766 (.add red11768 (.add red11769 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11735 (.add red11751 (.add red11761 (.add red11762 (.add red11763 (.add red11764 (.add red11761 red15709)))))))))))))))))))))))
def red15755 : Term Key := (.add red11779 (.add red11780 (.add red11719 (.add red11726 (.add red11731 (.add red11735 (.add red11736 (.add red11737 (.add red11738 (.add red11731 (.add red11747 (.add red11751 (.add red11752 (.add red11753 (.add red11754 (.add red11735 (.add red11751 (.add red11761 (.add red11762 (.add red11763 (.add red11764 (.add red11736 (.add red11752 red15732)))))))))))))))))))))))
def red15778 : Term Key := (.add red11760 (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11744 (.add red11760 (.add red11770 (.add red11776 red15755)))))))))))))))))))))))
def red15801 : Term Key := (.add red11758 (.add red11768 (.add red11774 (.add red11777 (.add red11778 (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11722 (.add red11729 (.add red11734 (.add red11738 (.add red11741 (.add red11743 (.add red11744 (.add red11734 (.add red11750 (.add red11754 (.add red11757 (.add red11759 red15778)))))))))))))))))))))))
def red15824 : Term Key := (.add red11737 (.add red11740 (.add red11742 (.add red11743 (.add red11733 (.add red11749 (.add red11753 (.add red11756 (.add red11758 (.add red11759 (.add red11737 (.add red11753 (.add red11763 (.add red11766 (.add red11768 (.add red11769 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11742 red15801)))))))))))))))))))))))
def red15847 : Term Key := (.add red11766 (.add red11767 (.add red11739 (.add red11755 (.add red11765 (.add red11771 (.add red11772 (.add red11773 (.add red11740 (.add red11756 (.add red11766 (.add red11772 (.add red11774 (.add red11775 (.add red11741 (.add red11757 (.add red11767 (.add red11773 (.add red11775 (.add red11776 (.add red11721 (.add red11728 (.add red11733 red15824)))))))))))))))))))))))
def red15870 : Term Key := (.add red11738 (.add red11754 (.add red11764 (.add red11767 (.add red11769 (.add red11770 (.add red11720 (.add red11727 (.add red11732 (.add red11736 (.add red11739 (.add red11740 (.add red11741 (.add red11732 (.add red11748 (.add red11752 (.add red11755 (.add red11756 (.add red11757 (.add red11736 (.add red11752 (.add red11762 (.add red11765 red15847)))))))))))))))))))))))
def red15893 : Term Key := (.add red11747 (.add red11751 (.add red11752 (.add red11753 (.add red11754 (.add red11735 (.add red11751 (.add red11761 (.add red11762 (.add red11763 (.add red11764 (.add red11736 (.add red11752 (.add red11762 (.add red11765 (.add red11766 (.add red11767 (.add red11737 (.add red11753 (.add red11763 (.add red11766 (.add red11768 (.add red11769 red15870)))))))))))))))))))))))
def red15916 : Term Key := (.add red11755 (.add red11756 (.add red11757 (.add red11733 (.add red11749 (.add red11753 (.add red11756 (.add red11758 (.add red11759 (.add red11734 (.add red11750 (.add red11754 (.add red11757 (.add red11759 (.add red11760 (.add red11719 (.add red11726 (.add red11731 (.add red11735 (.add red11736 (.add red11737 (.add red11738 (.add red11731 red15893)))))))))))))))))))))))
def red15937 : Term Key := (.add red11725 (.add red11730 (.add red11731 (.add red11732 (.add red11733 (.add red11734 (.add red11730 (.add (.mul (.arg (.prob .all .prev 5)) red4776) (.add red11747 (.add red11748 (.add red11749 (.add red11750 (.add red11731 (.add red11747 (.add red11751 (.add red11752 (.add red11753 (.add red11754 (.add red11732 (.add red11748 (.add red11752 red15916)))))))))))))))))))))
def red15960 : Term Key := (.add red11738 (.add red11720 (.add red11727 (.add red11732 (.add red11736 (.add red11739 (.add red11740 (.add red11741 (.add red11721 (.add red11728 (.add red11733 (.add red11737 (.add red11740 (.add red11742 (.add red11743 (.add red11722 (.add red11729 (.add red11734 (.add red11738 (.add red11741 (.add red11743 (.add red11744 (.add red11718 red15937)))))))))))))))))))))))
def red15981 : Term Key := (.add red11722 (.add red11717 (.add (.mul (.arg (.prob .all .prev 6)) red4826) (.add red11725 (.add red11726 (.add red11727 (.add red11728 (.add red11729 (.add red11718 (.add red11725 (.add red11730 (.add red11731 (.add red11732 (.add red11733 (.add red11734 (.add red11719 (.add red11726 (.add red11731 (.add red11735 (.add red11736 (.add red11737 red15960)))))))))))))))))))))
def entry900 : Entry := ⟨(.moment .q (.raw [1,1,1,1,1,1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 8)) red4871) (.add (.mul (.arg (.prob .all .prev 7)) red4854) (.add red11717 (.add red11718 (.add red11719 (.add red11720 (.add red11721 red15981)))))))) red11198)),fun _ _ => by code_refl⟩
def red15994 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4806)
def red15995 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4763)
def red15996 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4679)
def red15997 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4525)
def red15998 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4247)
def red16000 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4737)
def red16001 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4653)
def red16002 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4499)
def red16003 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4221)
def red16004 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4716)
def red16005 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4631)
def red16006 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4477)
def red16007 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4199)
def red16008 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4595)
def red16009 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4441)
def red16010 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4163)
def red16011 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4372)
def red16012 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4094)
def red16013 : Term Key := (.mul (.arg (.prob .all .prev 5)) red3970)
def red16015 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4610)
def red16016 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4456)
def red16017 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4178)
def red16018 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4573)
def red16019 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4419)
def red16020 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4141)
def red16021 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4350)
def red16022 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4072)
def red16023 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3948)
def red16024 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4556)
def red16025 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4402)
def red16026 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4124)
def red16027 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4332)
def red16028 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4054)
def red16029 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3930)
def red16030 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4303)
def red16031 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4025)
def red16032 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3901)
def red16033 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3851)
def red16035 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4385)
def red16036 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4107)
def red16037 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4315)
def red16038 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4037)
def red16039 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3913)
def red16040 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4285)
def red16041 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4007)
def red16042 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3883)
def red16043 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3833)
def red16044 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4272)
def red16045 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3994)
def red16046 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3872)
def red16047 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3820)
def red16048 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3798)
def red16050 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3981)
def red16051 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3861)
def red16052 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3807)
def red16053 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3785)
def red16054 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3777)
def red16056 : Term Key := (.add (.mul (.arg (.prob .all .prev 1)) red3769) .zero)
def red16060 : Term Key := (.add red16048 (.add red16053 (.add red16054 (.add red16054 red16056))))
def red16070 : Term Key := (.add red16033 (.add red16043 (.add red16047 (.add red16048 (.add red16047 (.add red16052 (.add red16053 (.add red16048 (.add red16053 (.add red16054 red16060))))))))))
def red16093 : Term Key := (.add red16043 (.add red16047 (.add red16048 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16046 (.add red16051 (.add red16052 (.add red16047 (.add red16052 (.add red16053 (.add red16033 (.add red16043 (.add red16047 (.add red16048 (.add red16047 (.add red16052 (.add red16053 (.add red16048 (.add red16053 (.add red16054 red16070)))))))))))))))))))))))
def red16107 : Term Key := (.add red16013 (.add red16023 (.add red16029 (.add red16032 (.add red16033 (.add red16029 (.add red16039 (.add red16042 (.add red16043 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16033 red16093))))))))))))))
def red16130 : Term Key := (.add red16043 (.add red16047 (.add red16048 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16046 (.add red16051 (.add red16052 (.add red16047 (.add red16052 (.add red16053 (.add red16033 (.add red16043 (.add red16047 (.add red16048 (.add red16047 (.add red16052 (.add red16053 (.add red16048 (.add red16053 (.add red16054 red16107)))))))))))))))))))))))
def red16153 : Term Key := (.add red16042 (.add red16046 (.add red16047 (.add red16046 (.add red16051 (.add red16052 (.add red16047 (.add red16052 (.add red16053 (.add red16013 (.add red16023 (.add red16029 (.add red16032 (.add red16033 (.add red16029 (.add red16039 (.add red16042 (.add red16043 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16033 red16130)))))))))))))))))))))))
def red16176 : Term Key := (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16045 (.add red16050 (.add red16051 (.add red16046 (.add red16051 (.add red16052 (.add red16032 red16153)))))))))))))))))))))))
def red16199 : Term Key := (.add red16047 (.add red16013 (.add red16023 (.add red16029 (.add red16032 (.add red16033 (.add red16029 (.add red16039 (.add red16042 (.add red16043 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16033 (.add red16043 (.add red16047 (.add red16048 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 red16176)))))))))))))))))))))))
def red16222 : Term Key := (.add red16038 (.add red16041 (.add red16042 (.add red16029 (.add red16039 (.add red16042 (.add red16043 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16032 (.add red16042 (.add red16046 red16199)))))))))))))))))))))))
def red16245 : Term Key := (.add red16026 (.add red16028 (.add red16029 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16013 (.add red16023 (.add red16029 (.add red16032 (.add red16033 (.add red16010 (.add red16020 (.add red16026 (.add red16028 (.add red16029 (.add red16026 (.add red16036 (.add red16038 (.add red16039 (.add red16028 red16222)))))))))))))))))))))))
def red16258 : Term Key := (.add red15998 (.add red16003 (.add red16007 (.add red16010 (.add red16012 (.add red16013 (.add red16007 (.add red16017 (.add red16020 (.add red16022 (.add red16023 (.add red16010 (.add red16020 red16245)))))))))))))
def red16281 : Term Key := (.add red16043 (.add red16047 (.add red16048 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16046 (.add red16051 (.add red16052 (.add red16047 (.add red16052 (.add red16053 (.add red16033 (.add red16043 (.add red16047 (.add red16048 (.add red16047 (.add red16052 (.add red16053 (.add red16048 (.add red16053 (.add red16054 red16258)))))))))))))))))))))))
def red16304 : Term Key := (.add red16042 (.add red16046 (.add red16047 (.add red16046 (.add red16051 (.add red16052 (.add red16047 (.add red16052 (.add red16053 (.add red16013 (.add red16023 (.add red16029 (.add red16032 (.add red16033 (.add red16029 (.add red16039 (.add red16042 (.add red16043 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16033 red16281)))))))))))))))))))))))
def red16327 : Term Key := (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16045 (.add red16050 (.add red16051 (.add red16046 (.add red16051 (.add red16052 (.add red16032 red16304)))))))))))))))))))))))
def red16350 : Term Key := (.add red16047 (.add red16013 (.add red16023 (.add red16029 (.add red16032 (.add red16033 (.add red16029 (.add red16039 (.add red16042 (.add red16043 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16033 (.add red16043 (.add red16047 (.add red16048 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 red16327)))))))))))))))))))))))
def red16373 : Term Key := (.add red16038 (.add red16041 (.add red16042 (.add red16029 (.add red16039 (.add red16042 (.add red16043 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16032 (.add red16042 (.add red16046 red16350)))))))))))))))))))))))
def red16396 : Term Key := (.add red16026 (.add red16028 (.add red16029 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16013 (.add red16023 (.add red16029 (.add red16032 (.add red16033 (.add red16010 (.add red16020 (.add red16026 (.add red16028 (.add red16029 (.add red16026 (.add red16036 (.add red16038 (.add red16039 (.add red16028 red16373)))))))))))))))))))))))
def red16419 : Term Key := (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16046 (.add red16051 (.add red16052 (.add red16047 (.add red16052 (.add red16053 (.add red15998 (.add red16003 (.add red16007 (.add red16010 (.add red16012 (.add red16013 (.add red16007 (.add red16017 (.add red16020 (.add red16022 (.add red16023 (.add red16010 (.add red16020 red16396)))))))))))))))))))))))
def red16442 : Term Key := (.add red16032 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16045 (.add red16050 (.add red16051 (.add red16046 (.add red16051 (.add red16052 red16419)))))))))))))))))))))))
def red16463 : Term Key := (.add red16045 (.add red16044 (.add (.mul (.arg (.prob .all .prev 2)) red4259) (.add red16050 (.add red16045 (.add red16050 (.add red16051 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16045 (.add red16050 (.add red16051 (.add red16046 (.add red16051 (.add red16052 (.add red16012 (.add red16022 (.add red16028 (.add red16031 red16442)))))))))))))))))))))
def red16486 : Term Key := (.add red16042 (.add red16046 (.add red16047 (.add red16011 (.add red16021 (.add red16027 (.add red16030 (.add red16031 (.add red16027 (.add red16037 (.add red16040 (.add red16041 (.add red16030 (.add red16040 (.add red16044 (.add red16045 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16030 (.add red16040 (.add red16044 red16463)))))))))))))))))))))))
def red16509 : Term Key := (.add red16041 (.add red16030 (.add red16040 (.add red16044 (.add red16045 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16032 red16486)))))))))))))))))))))))
def red16532 : Term Key := (.add red16025 (.add red16027 (.add red16028 (.add red16025 (.add red16035 (.add red16037 (.add red16038 (.add red16027 (.add red16037 (.add red16040 (.add red16041 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16011 (.add red16021 (.add red16027 (.add red16030 (.add red16031 (.add red16027 (.add red16037 (.add red16040 red16509)))))))))))))))))))))))
def red16555 : Term Key := (.add red16012 (.add red16006 (.add red16016 (.add red16019 (.add red16021 (.add red16022 (.add red16009 (.add red16019 (.add red16025 (.add red16027 (.add red16028 (.add red16011 (.add red16021 (.add red16027 (.add red16030 (.add red16031 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16009 (.add red16019 red16532)))))))))))))))))))))))
def red16578 : Term Key := (.add red16047 (.add red16013 (.add red16023 (.add red16029 (.add red16032 (.add red16033 (.add red16029 (.add red16039 (.add red16042 (.add red16043 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16033 (.add red16043 (.add red16047 (.add red16048 (.add red15997 (.add red16002 (.add red16006 (.add red16009 (.add red16011 red16555)))))))))))))))))))))))
def red16601 : Term Key := (.add red16038 (.add red16041 (.add red16042 (.add red16029 (.add red16039 (.add red16042 (.add red16043 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16032 (.add red16042 (.add red16046 red16578)))))))))))))))))))))))
def red16624 : Term Key := (.add red16026 (.add red16028 (.add red16029 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16013 (.add red16023 (.add red16029 (.add red16032 (.add red16033 (.add red16010 (.add red16020 (.add red16026 (.add red16028 (.add red16029 (.add red16026 (.add red16036 (.add red16038 (.add red16039 (.add red16028 red16601)))))))))))))))))))))))
def red16647 : Term Key := (.add red16041 (.add red16042 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red15998 (.add red16003 (.add red16007 (.add red16010 (.add red16012 (.add red16013 (.add red16007 (.add red16017 (.add red16020 (.add red16022 (.add red16023 (.add red16010 (.add red16020 red16624)))))))))))))))))))))))
def red16670 : Term Key := (.add red16021 (.add red16027 (.add red16030 (.add red16031 (.add red16027 (.add red16037 (.add red16040 (.add red16041 (.add red16030 (.add red16040 (.add red16044 (.add red16045 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16028 (.add red16038 red16647)))))))))))))))))))))))
def red16693 : Term Key := (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16009 (.add red16019 (.add red16025 (.add red16027 (.add red16028 (.add red16025 (.add red16035 (.add red16037 (.add red16038 (.add red16027 (.add red16037 (.add red16040 (.add red16041 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16011 red16670)))))))))))))))))))))))
def red16716 : Term Key := (.add red16042 (.add red16043 (.add red15997 (.add red16002 (.add red16006 (.add red16009 (.add red16011 (.add red16012 (.add red16006 (.add red16016 (.add red16019 (.add red16021 (.add red16022 (.add red16009 (.add red16019 (.add red16025 (.add red16027 (.add red16028 (.add red16011 (.add red16021 (.add red16027 (.add red16030 (.add red16031 red16693)))))))))))))))))))))))
def red16739 : Term Key := (.add red16027 (.add red16037 (.add red16040 (.add red16041 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16010 (.add red16020 (.add red16026 (.add red16028 (.add red16029 (.add red16026 (.add red16036 (.add red16038 (.add red16039 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16029 (.add red16039 red16716)))))))))))))))))))))))
def red16760 : Term Key := (.add red16024 (.add (.mul (.arg (.prob .all .prev 3)) red4539) (.add red16035 (.add red16036 (.add red16025 (.add red16035 (.add red16037 (.add red16038 (.add red16026 (.add red16036 (.add red16038 (.add red16039 (.add red16009 (.add red16019 (.add red16025 (.add red16027 (.add red16028 (.add red16025 (.add red16035 (.add red16037 (.add red16038 red16739)))))))))))))))))))))
def red16783 : Term Key := (.add red16018 (.add red16019 (.add red16020 (.add red16008 (.add red16018 (.add red16024 (.add red16025 (.add red16026 (.add red16009 (.add red16019 (.add red16025 (.add red16027 (.add red16028 (.add red16010 (.add red16020 (.add red16026 (.add red16028 (.add red16029 (.add red16008 (.add red16018 (.add red16024 (.add red16025 (.add red16026 red16760)))))))))))))))))))))))
def red16806 : Term Key := (.add red16010 (.add red16020 (.add red16026 (.add red16028 (.add red16029 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16013 (.add red16023 (.add red16029 (.add red16032 (.add red16033 (.add red15996 (.add red16001 (.add red16005 (.add red16008 (.add red16009 (.add red16010 (.add red16005 (.add red16015 red16783)))))))))))))))))))))))
def red16829 : Term Key := (.add red16027 (.add red16028 (.add red16011 (.add red16021 (.add red16027 (.add red16030 (.add red16031 (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red15998 (.add red16003 (.add red16007 (.add red16010 (.add red16012 (.add red16013 (.add red16007 (.add red16017 (.add red16020 (.add red16022 (.add red16023 red16806)))))))))))))))))))))))
def red16852 : Term Key := (.add red16019 (.add red16025 (.add red16027 (.add red16028 (.add red16010 (.add red16020 (.add red16026 (.add red16028 (.add red16029 (.add red15997 (.add red16002 (.add red16006 (.add red16009 (.add red16011 (.add red16012 (.add red16006 (.add red16016 (.add red16019 (.add red16021 (.add red16022 (.add red16009 (.add red16019 (.add red16025 red16829)))))))))))))))))))))))
def red16875 : Term Key := (.add red16022 (.add red16007 (.add red16017 (.add red16020 (.add red16022 (.add red16023 (.add red15996 (.add red16001 (.add red16005 (.add red16008 (.add red16009 (.add red16010 (.add red16005 (.add red16015 (.add red16018 (.add red16019 (.add red16020 (.add red16008 (.add red16018 (.add red16024 (.add red16025 (.add red16026 (.add red16009 red16852)))))))))))))))))))))))
def red16896 : Term Key := (.add red16013 (.add red15995 (.add red16000 (.add red16004 (.add red16005 (.add red16006 (.add red16007 (.add red16004 (.add (.mul (.arg (.prob .all .prev 4)) red4695) (.add red16015 (.add red16016 (.add red16017 (.add red16005 (.add red16015 (.add red16018 (.add red16019 (.add red16020 (.add red16006 (.add red16016 (.add red16019 (.add red16021 red16875)))))))))))))))))))))
def red16919 : Term Key := (.add red15995 (.add red16000 (.add red16004 (.add red16005 (.add red16006 (.add red16007 (.add red15996 (.add red16001 (.add red16005 (.add red16008 (.add red16009 (.add red16010 (.add red15997 (.add red16002 (.add red16006 (.add red16009 (.add red16011 (.add red16012 (.add red15998 (.add red16003 (.add red16007 (.add red16010 (.add red16012 red16896)))))))))))))))))))))))
def entry901 : Entry := ⟨(.moment .q (.raw [1,1,1,1,1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 7)) red4862) (.add (.mul (.arg (.prob .all .prev 6)) red4832) (.add red15994 (.add red15995 (.add red15996 (.add red15997 (.add red15998 (.add red15994 (.add (.mul (.arg (.prob .all .prev 5)) red4781) (.add red16000 (.add red16001 (.add red16002 (.add red16003 red16919)))))))))))))) red11202)),fun _ _ => by code_refl⟩
def red16938 : Term Key := (.mul .one (.sub (.mul .one red12725) red11206))
def entry902 : Entry := ⟨(.moment .q (.raw [1,1,1,1,1,1,2])),red16938,fun _ _ => by code_refl⟩
def red16941 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4750)
def red16942 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4666)
def red16943 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4512)
def red16944 : Term Key := (.mul (.arg (.prob .all .prev 5)) red4234)
def red16946 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4620)
def red16947 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4466)
def red16948 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4188)
def red16949 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4584)
def red16950 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4430)
def red16951 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4152)
def red16952 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4361)
def red16953 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4083)
def red16954 : Term Key := (.mul (.arg (.prob .all .prev 4)) red3959)
def red16956 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4393)
def red16957 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4115)
def red16958 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4323)
def red16959 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4045)
def red16960 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3921)
def red16961 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4294)
def red16962 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4016)
def red16963 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3892)
def red16964 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3842)
def red16966 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3987)
def red16967 : Term Key := (.mul (.arg (.prob .all .prev 2)) red2509)
def red16968 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3813)
def red16969 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3791)
def red16971 : Term Key := (.add (.mul (.arg (.prob .all .prev 1)) red2506) .zero)
def red16975 : Term Key := (.add red16964 (.add red16968 (.add red16969 (.add red16969 red16971))))
def red16985 : Term Key := (.add red16954 (.add red16960 (.add red16963 (.add red16964 (.add red16963 (.add red16967 (.add red16968 (.add red16964 (.add red16968 (.add red16969 red16975))))))))))
def red17008 : Term Key := (.add red16960 (.add red16963 (.add red16964 (.add red16953 (.add red16959 (.add red16962 (.add red16963 (.add red16962 (.add red16966 (.add red16967 (.add red16963 (.add red16967 (.add red16968 (.add red16954 (.add red16960 (.add red16963 (.add red16964 (.add red16963 (.add red16967 (.add red16968 (.add red16964 (.add red16968 (.add red16969 red16985)))))))))))))))))))))))
def red17022 : Term Key := (.add red16944 (.add red16948 (.add red16951 (.add red16953 (.add red16954 (.add red16951 (.add red16957 (.add red16959 (.add red16960 (.add red16953 (.add red16959 (.add red16962 (.add red16963 (.add red16954 red17008))))))))))))))
def red17045 : Term Key := (.add red16960 (.add red16963 (.add red16964 (.add red16953 (.add red16959 (.add red16962 (.add red16963 (.add red16962 (.add red16966 (.add red16967 (.add red16963 (.add red16967 (.add red16968 (.add red16954 (.add red16960 (.add red16963 (.add red16964 (.add red16963 (.add red16967 (.add red16968 (.add red16964 (.add red16968 (.add red16969 red17022)))))))))))))))))))))))
def red17068 : Term Key := (.add red16959 (.add red16962 (.add red16963 (.add red16962 (.add red16966 (.add red16967 (.add red16963 (.add red16967 (.add red16968 (.add red16944 (.add red16948 (.add red16951 (.add red16953 (.add red16954 (.add red16951 (.add red16957 (.add red16959 (.add red16960 (.add red16953 (.add red16959 (.add red16962 (.add red16963 (.add red16954 red17045)))))))))))))))))))))))
def red17089 : Term Key := (.add red16958 (.add red16959 (.add red16952 (.add red16958 (.add red16961 (.add red16962 (.add red16953 (.add red16959 (.add red16962 (.add red16963 (.add red16952 (.add red16958 (.add red16961 (.add red16962 (.add red16961 (.add (.mul (.arg (.prob .all .prev 2)) red4265) (.add red16966 (.add red16962 (.add red16966 (.add red16967 (.add red16953 red17068)))))))))))))))))))))
def red17112 : Term Key := (.add red16948 (.add red16951 (.add red16953 (.add red16954 (.add red16951 (.add red16957 (.add red16959 (.add red16960 (.add red16953 (.add red16959 (.add red16962 (.add red16963 (.add red16954 (.add red16960 (.add red16963 (.add red16964 (.add red16943 (.add red16947 (.add red16950 (.add red16952 (.add red16953 (.add red16950 (.add red16956 red17089)))))))))))))))))))))))
def red17135 : Term Key := (.add red16959 (.add red16951 (.add red16957 (.add red16959 (.add red16960 (.add red16943 (.add red16947 (.add red16950 (.add red16952 (.add red16953 (.add red16950 (.add red16956 (.add red16958 (.add red16959 (.add red16952 (.add red16958 (.add red16961 (.add red16962 (.add red16953 (.add red16959 (.add red16962 (.add red16963 (.add red16944 red17112)))))))))))))))))))))))
def red17156 : Term Key := (.add red16947 (.add red16950 (.add red16952 (.add red16953 (.add red16944 (.add red16948 (.add red16951 (.add red16953 (.add red16954 (.add red16942 (.add red16946 (.add red16949 (.add red16950 (.add red16951 (.add red16949 (.add (.mul (.arg (.prob .all .prev 3)) red4547) (.add red16956 (.add red16957 (.add red16950 (.add red16956 (.add red16958 red17135)))))))))))))))))))))
def red17173 : Term Key := (.add (.mul (.arg (.prob .all .prev 6)) red4847) (.add (.mul (.arg (.prob .all .prev 5)) red4793) (.add red16941 (.add red16942 (.add red16943 (.add red16944 (.add red16941 (.add (.mul (.arg (.prob .all .prev 4)) red4705) (.add red16946 (.add red16947 (.add red16948 (.add red16942 (.add red16946 (.add red16949 (.add red16950 (.add red16951 (.add red16943 red17156)))))))))))))))))
def entry903 : Entry := ⟨(.moment .q (.raw [1,1,1,1,1,1])),(.mul .one (.sub (.mul .one red17173) red11210)),fun _ _ => by code_refl⟩
def red17179 : Term Key := (.mul .one (.sub (.mul .one red16258) red11214))
def entry904 : Entry := ⟨(.moment .q (.raw [1,1,1,1,1,2])),red17179,fun _ _ => by code_refl⟩
def red17182 : Term Key := (.mul .one (.sub (.mul .one red12051) red11218))
def entry905 : Entry := ⟨(.moment .q (.raw [1,1,1,1,1,3])),red17182,fun _ _ => by code_refl⟩
def red17185 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4643)
def red17186 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4489)
def red17187 : Term Key := (.mul (.arg (.prob .all .prev 4)) red4211)
def red17189 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4411)
def red17190 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4133)
def red17191 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4342)
def red17192 : Term Key := (.mul (.arg (.prob .all .prev 3)) red4064)
def red17193 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3940)
def red17195 : Term Key := (.mul (.arg (.prob .all .prev 2)) red4001)
def red17196 : Term Key := (.mul (.arg (.prob .all .prev 2)) red2495)
def red17197 : Term Key := (.mul (.arg (.prob .all .prev 2)) red3827)
def red17199 : Term Key := (.add (.mul (.arg (.prob .all .prev 1)) red2492) .zero)
def red17203 : Term Key := (.add red17193 (.add red17196 (.add red17197 (.add red17197 red17199))))
def red17213 : Term Key := (.add red17187 (.add red17190 (.add red17192 (.add red17193 (.add red17192 (.add red17195 (.add red17196 (.add red17193 (.add red17196 (.add red17197 red17203))))))))))
def red17234 : Term Key := (.add red17193 (.add red17186 (.add red17189 (.add red17191 (.add red17192 (.add red17191 (.add (.mul (.arg (.prob .all .prev 2)) red4279) (.add red17195 (.add red17192 (.add red17195 (.add red17196 (.add red17187 (.add red17190 (.add red17192 (.add red17193 (.add red17192 (.add red17195 (.add red17196 (.add red17193 (.add red17196 (.add red17197 red17213)))))))))))))))))))))
def red17251 : Term Key := (.mul .one (.add (.mul (.arg (.prob .all .prev 5)) red4820) (.add (.mul (.arg (.prob .all .prev 4)) red4727) (.add red17185 (.add red17186 (.add red17187 (.add red17185 (.add (.mul (.arg (.prob .all .prev 3)) red4565) (.add red17189 (.add red17190 (.add red17186 (.add red17189 (.add red17191 (.add red17192 (.add red17187 (.add red17190 (.add red17192 red17234)))))))))))))))))
def entry906 : Entry := ⟨(.moment .q (.raw [1,1,1,1,1])),(.mul .one (.sub red17251 red11222)),fun _ _ => by code_refl⟩
def red17276 : Term Key := (.add red11831 (.add red11836 (.add red11837 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 red11900)))))))))))))))))))))))
def red17299 : Term Key := (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 red17276)))))))))))))))))))))))
def red17322 : Term Key := (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11834 (.add red11841 (.add red11842 (.add red11835 (.add red11842 (.add red11843 (.add red11814 red17299)))))))))))))))))))))))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup12

/- Erdos1020General/CodeLookup13.lean -/
section FileCodeLookup13
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red17345 : Term Key := (.add red11836 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 red17322)))))))))))))))))))))))
def red17368 : Term Key := (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 red17345)))))))))))))))))))))))
def red17391 : Term Key := (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 red17368)))))))))))))))))))))))
def red17407 : Term Key := (.mul .one (.sub (.mul .one (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 red17391)))))))))))))) red11226))
def entry907 : Entry := ⟨(.moment .q (.raw [1,1,1,1,2,2])),red17407,fun _ _ => by code_refl⟩
def red17410 : Term Key := (.mul .one (.sub (.mul .one red17022) red11230))
def entry908 : Entry := ⟨(.moment .q (.raw [1,1,1,1,2])),red17410,fun _ _ => by code_refl⟩
def red17413 : Term Key := (.mul .one (.sub (.mul .one red16107) red11234))
def entry909 : Entry := ⟨(.moment .q (.raw [1,1,1,1,3])),red17413,fun _ _ => by code_refl⟩
def red17416 : Term Key := (.mul .one (.sub (.mul .one red11900) red11238))
def entry910 : Entry := ⟨(.moment .q (.raw [1,1,1,1,4])),red17416,fun _ _ => by code_refl⟩
def red17419 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3128)
def red17420 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3150)
def red17422 : Term Key := (.mul (.arg (.prob .all .prev 2)) red2235)
def red17423 : Term Key := (.mul (.arg (.prob .all .prev 2)) red2485)
def red17425 : Term Key := (.add (.mul (.arg (.prob .all .prev 1)) red2232) .zero)
def red17429 : Term Key := (.add red17420 (.add red17422 (.add red17423 (.add red17423 red17425))))
def entry911 : Entry := ⟨(.moment .q (.raw [1,1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 4)) red3190) (.add (.mul (.arg (.prob .all .prev 3)) red3089) (.add red17419 (.add red17420 (.add red17419 (.add (.mul (.arg (.prob .all .prev 2)) red3056) (.add red17422 (.add red17420 (.add red17422 (.add red17423 red17429))))))))))) red11182)),fun _ _ => by code_refl⟩
def red17465 : Term Key := (.add red16042 (.add red16046 (.add red16047 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16045 (.add red16050 (.add red16051 (.add red16046 (.add red16051 (.add red16052 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16046 (.add red16051 (.add red16052 (.add red16047 (.add red16052 (.add red16053 red16070)))))))))))))))))))))))
def red17482 : Term Key := (.mul .one (.sub (.mul .one (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16032 red17465))))))))))))))) red11243))
def entry912 : Entry := ⟨(.moment .q (.raw [1,1,1,2,2])),red17482,fun _ _ => by code_refl⟩
def red17485 : Term Key := (.mul .one (.sub (.mul .one red17213) red11251))
def entry913 : Entry := ⟨(.moment .q (.raw [1,1,1,2])),red17485,fun _ _ => by code_refl⟩
def red17488 : Term Key := (.mul .one (.sub (.mul .one red16985) red11255))
def entry914 : Entry := ⟨(.moment .q (.raw [1,1,1,3])),red17488,fun _ _ => by code_refl⟩
def red17491 : Term Key := (.mul .one (.sub (.mul .one red16070) red11259))
def entry915 : Entry := ⟨(.moment .q (.raw [1,1,1,4])),red17491,fun _ _ => by code_refl⟩
def red17494 : Term Key := (.mul (.arg (.prob .all .prev 2)) red2221)
def red17496 : Term Key := (.add (.mul (.arg (.prob .all .prev 1)) red2218) .zero)
def entry916 : Entry := ⟨(.moment .q (.raw [1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 3)) red3169) (.add (.mul (.arg (.prob .all .prev 2)) red3076) (.add red17494 (.add red17494 red17496))))) red2644)),fun _ _ => by code_refl⟩
def entry917 : Entry := ⟨(.moment .q (.raw [1,1,2,1,1,1,1])),red16938,fun _ _ => by code_refl⟩
def entry918 : Entry := ⟨(.moment .q (.raw [1,1,2,1,1,1])),red17179,fun _ _ => by code_refl⟩
def entry919 : Entry := ⟨(.moment .q (.raw [1,1,2,1,1,2])),red17407,fun _ _ => by code_refl⟩
def entry920 : Entry := ⟨(.moment .q (.raw [1,1,2,1,1])),red17410,fun _ _ => by code_refl⟩
def entry921 : Entry := ⟨(.moment .q (.raw [1,1,2,1,2])),red17482,fun _ _ => by code_refl⟩
def red17526 : Term Key := (.add red11831 (.add red11836 (.add red11837 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 red11863)))))))))))))))))))))))
def red17543 : Term Key := (.mul .one (.sub (.mul .one (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 red17526))))))))))))))) red11247))
def entry922 : Entry := ⟨(.moment .q (.raw [1,1,2,1,3])),red17543,fun _ _ => by code_refl⟩
def entry923 : Entry := ⟨(.moment .q (.raw [1,1,2,1])),red17485,fun _ _ => by code_refl⟩
def red17553 : Term Key := (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 red11853))))))))))
def red17576 : Term Key := (.add red11826 (.add red11830 (.add red11831 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11834 (.add red11841 (.add red11842 (.add red11835 (.add red11842 (.add red11843 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 red17553)))))))))))))))))))))))
def red17593 : Term Key := (.mul .one (.sub (.mul .one (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 red17576))))))))))))))) red11268))
def entry924 : Entry := ⟨(.moment .q (.raw [1,1,2,2,2])),red17593,fun _ _ => by code_refl⟩
def red17606 : Term Key := (.mul .one (.sub (.mul .one (.add red16953 (.add red16959 (.add red16962 (.add red16963 (.add red16962 (.add red16966 (.add red16967 (.add red16963 (.add red16967 (.add red16968 red16975))))))))))) red11272))
def entry925 : Entry := ⟨(.moment .q (.raw [1,1,2,2])),red17606,fun _ _ => by code_refl⟩
def red17619 : Term Key := (.mul .one (.sub (.mul .one (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16046 (.add red16051 (.add red16052 (.add red16047 (.add red16052 (.add red16053 red16060))))))))))) red11276))
def entry926 : Entry := ⟨(.moment .q (.raw [1,1,2,3])),red17619,fun _ _ => by code_refl⟩
def red17622 : Term Key := (.mul .one (.sub (.mul .one red17553) red11280))
def entry927 : Entry := ⟨(.moment .q (.raw [1,1,2,4])),red17622,fun _ _ => by code_refl⟩
def red17625 : Term Key := (.mul .one (.sub (.mul .one red17429) red2658))
def entry928 : Entry := ⟨(.moment .q (.raw [1,1,2])),red17625,fun _ _ => by code_refl⟩
def red17628 : Term Key := (.mul .one (.sub (.mul .one red17203) red2672))
def entry929 : Entry := ⟨(.moment .q (.raw [1,1,3])),red17628,fun _ _ => by code_refl⟩
def red17631 : Term Key := (.mul .one (.sub (.mul .one red16975) red11290))
def entry930 : Entry := ⟨(.moment .q (.raw [1,1,4])),red17631,fun _ _ => by code_refl⟩
def red17634 : Term Key := (.add (.mul (.arg (.prob .all .prev 1)) red2197) .zero)
def entry931 : Entry := ⟨(.moment .q (.raw [1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 2)) red2203) red17634)) red2605)),fun _ _ => by code_refl⟩
def entry932 : Entry := ⟨(.moment .q (.raw [1,2,1,1,1,1])),red17179,fun _ _ => by code_refl⟩
def entry933 : Entry := ⟨(.moment .q (.raw [1,2,1,1,1])),red17410,fun _ _ => by code_refl⟩
def entry934 : Entry := ⟨(.moment .q (.raw [1,2,1,1,2])),red17482,fun _ _ => by code_refl⟩
def entry935 : Entry := ⟨(.moment .q (.raw [1,2,1,1])),red17485,fun _ _ => by code_refl⟩
def entry936 : Entry := ⟨(.moment .q (.raw [1,2,1,2])),red17606,fun _ _ => by code_refl⟩
def entry937 : Entry := ⟨(.moment .q (.raw [1,2,1,3])),red17619,fun _ _ => by code_refl⟩
def entry938 : Entry := ⟨(.moment .q (.raw [1,2,1])),red17625,fun _ _ => by code_refl⟩
def red17641 : Term Key := (.add red16047 (.add red16052 (.add red16053 (.add red16054 red16056))))
def red17654 : Term Key := (.mul .one (.sub (.mul .one (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16045 (.add red16050 (.add red16051 (.add red16047 (.add red16052 (.add red16053 red17641))))))))))) red11303))
def entry939 : Entry := ⟨(.moment .q (.raw [1,2,2,2])),red17654,fun _ _ => by code_refl⟩
def red17660 : Term Key := (.mul .one (.sub (.mul .one (.add red17192 (.add red17195 (.add red17196 (.add red17197 red17199))))) red11311))
def entry940 : Entry := ⟨(.moment .q (.raw [1,2,2])),red17660,fun _ _ => by code_refl⟩
def red17666 : Term Key := (.mul .one (.sub (.mul .one (.add red16963 (.add red16967 (.add red16968 (.add red16969 red16971))))) red11315))
def entry941 : Entry := ⟨(.moment .q (.raw [1,2,3])),red17666,fun _ _ => by code_refl⟩
def red17669 : Term Key := (.mul .one (.sub (.mul .one red17641) red11319))
def entry942 : Entry := ⟨(.moment .q (.raw [1,2,4])),red17669,fun _ _ => by code_refl⟩
def red17672 : Term Key := (.mul .one (.sub (.mul .one (.add red17494 red17496)) red2248))
def entry943 : Entry := ⟨(.moment .q (.raw [1,2])),red17672,fun _ _ => by code_refl⟩
def entry944 : Entry := ⟨(.moment .q (.raw [1,3,1,1,1,1])),red17182,fun _ _ => by code_refl⟩
def entry945 : Entry := ⟨(.moment .q (.raw [1,3,1,1,1])),red17413,fun _ _ => by code_refl⟩
def entry946 : Entry := ⟨(.moment .q (.raw [1,3,1,1,2])),red17543,fun _ _ => by code_refl⟩
def entry947 : Entry := ⟨(.moment .q (.raw [1,3,1,1])),red17488,fun _ _ => by code_refl⟩
def entry948 : Entry := ⟨(.moment .q (.raw [1,3,1,2])),red17619,fun _ _ => by code_refl⟩
def entry949 : Entry := ⟨(.moment .q (.raw [1,3,1,3])),(.mul .one (.sub (.mul .one (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 red11853))))))))))) red11285)),fun _ _ => by code_refl⟩
def entry950 : Entry := ⟨(.moment .q (.raw [1,3,1])),red17628,fun _ _ => by code_refl⟩
def red17701 : Term Key := (.mul .one (.sub (.mul .one (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11835 (.add red11842 (.add red11843 (.add red11837 (.add red11844 (.add red11845 (.add red11837 (.add red11844 (.add red11845 (.add red11846 red11849))))))))))))))) red11307))
def entry951 : Entry := ⟨(.moment .q (.raw [1,3,2,2])),red17701,fun _ _ => by code_refl⟩
def entry952 : Entry := ⟨(.moment .q (.raw [1,3,2])),red17666,fun _ _ => by code_refl⟩
def red17707 : Term Key := (.mul .one (.sub (.mul .one (.add red16046 (.add red16051 (.add red16052 (.add red16054 red16056))))) red11328))
def entry953 : Entry := ⟨(.moment .q (.raw [1,3,3])),red17707,fun _ _ => by code_refl⟩
def red17713 : Term Key := (.mul .one (.sub (.mul .one (.add red11836 (.add red11843 (.add red11844 (.add red11846 red11849))))) red11332))
def entry954 : Entry := ⟨(.moment .q (.raw [1,3,4])),red17713,fun _ _ => by code_refl⟩
def red17716 : Term Key := (.mul .one (.sub (.mul .one (.add red17423 red17425)) red2627))
def entry955 : Entry := ⟨(.moment .q (.raw [1,3])),red17716,fun _ _ => by code_refl⟩
def red17719 : Term Key := (.mul .one (.sub (.mul .one (.add red17197 red17199)) red11335))
def entry956 : Entry := ⟨(.moment .q (.raw [1,4])),red17719,fun _ _ => by code_refl⟩
def entry957 : Entry := ⟨(.moment .q (.raw [1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 1)) red2200) .zero)) red2562)),fun _ _ => by code_refl⟩
def entry958 : Entry := ⟨(.moment .q (.raw [2,1,1,1,1])),red17410,fun _ _ => by code_refl⟩
def entry959 : Entry := ⟨(.moment .q (.raw [2,1,1,1])),red17485,fun _ _ => by code_refl⟩
def entry960 : Entry := ⟨(.moment .q (.raw [2,1,1,2])),red17606,fun _ _ => by code_refl⟩
def entry961 : Entry := ⟨(.moment .q (.raw [2,1,1])),red17625,fun _ _ => by code_refl⟩
def entry962 : Entry := ⟨(.moment .q (.raw [2,1,2])),red17660,fun _ _ => by code_refl⟩
def entry963 : Entry := ⟨(.moment .q (.raw [2,1,3])),red17666,fun _ _ => by code_refl⟩
def entry964 : Entry := ⟨(.moment .q (.raw [2,1])),red17672,fun _ _ => by code_refl⟩
def entry965 : Entry := ⟨(.moment .q (.raw [2,2,1,1,1,1])),red17407,fun _ _ => by code_refl⟩
def entry966 : Entry := ⟨(.moment .q (.raw [2,2,1,1,1])),red17482,fun _ _ => by code_refl⟩
def entry967 : Entry := ⟨(.moment .q (.raw [2,2,1,1,2])),red17593,fun _ _ => by code_refl⟩
def entry968 : Entry := ⟨(.moment .q (.raw [2,2,1,1])),red17606,fun _ _ => by code_refl⟩
def entry969 : Entry := ⟨(.moment .q (.raw [2,2,1,2])),red17654,fun _ _ => by code_refl⟩
def entry970 : Entry := ⟨(.moment .q (.raw [2,2,1,3])),red17701,fun _ _ => by code_refl⟩
def entry971 : Entry := ⟨(.moment .q (.raw [2,2,1])),red17660,fun _ _ => by code_refl⟩
def red17728 : Term Key := (.add red11831 (.add red11843 (.add red11845 (.add red11845 red11849))))
def entry972 : Entry := ⟨(.moment .q (.raw [2,2,2,2])),(.mul .one (.sub (.mul .one (.add red11796 (.add red11822 (.add red11829 (.add red11831 (.add red11829 (.add red11841 (.add red11843 (.add red11831 (.add red11843 (.add red11845 red17728))))))))))) red11352)),fun _ _ => by code_refl⟩
def entry973 : Entry := ⟨(.moment .q (.raw [2,2,2])),(.mul .one (.sub (.mul .one (.add red16959 (.add red16966 (.add red16968 (.add red16968 red16971))))) red11356)),fun _ _ => by code_refl⟩
def red17755 : Term Key := (.mul .one (.sub (.mul .one (.add red16042 (.add red16051 (.add red16053 (.add red16053 red16056))))) red11360))
def entry974 : Entry := ⟨(.moment .q (.raw [2,2,3])),red17755,fun _ _ => by code_refl⟩
def red17758 : Term Key := (.mul .one (.sub (.mul .one red17728) red11364))
def entry975 : Entry := ⟨(.moment .q (.raw [2,2,4])),red17758,fun _ _ => by code_refl⟩
def entry976 : Entry := ⟨(.moment .q (.raw [2,2])),(.mul .one (.sub (.mul .one (.add red17422 red17425)) red2265)),fun _ _ => by code_refl⟩
def red17766 : Term Key := (.mul .one (.sub (.mul .one (.add red17196 red17199)) red2282))
def entry977 : Entry := ⟨(.moment .q (.raw [2,3])),red17766,fun _ _ => by code_refl⟩
def red17769 : Term Key := (.mul .one (.sub (.mul .one (.add red16968 red16971)) red11374))
def entry978 : Entry := ⟨(.moment .q (.raw [2,4])),red17769,fun _ _ => by code_refl⟩
def entry979 : Entry := ⟨(.moment .q (.raw [2])),(.mul .one (.sub (.mul .one red17634) red2245)),fun _ _ => by code_refl⟩
def entry980 : Entry := ⟨(.moment .q (.raw [3,1,1,1,1])),red17413,fun _ _ => by code_refl⟩
def entry981 : Entry := ⟨(.moment .q (.raw [3,1,1,1])),red17488,fun _ _ => by code_refl⟩
def entry982 : Entry := ⟨(.moment .q (.raw [3,1,1,2])),red17619,fun _ _ => by code_refl⟩
def entry983 : Entry := ⟨(.moment .q (.raw [3,1,1])),red17628,fun _ _ => by code_refl⟩
def entry984 : Entry := ⟨(.moment .q (.raw [3,1,2])),red17666,fun _ _ => by code_refl⟩
def entry985 : Entry := ⟨(.moment .q (.raw [3,1,3])),red17707,fun _ _ => by code_refl⟩
def entry986 : Entry := ⟨(.moment .q (.raw [3,1])),red17716,fun _ _ => by code_refl⟩
def entry987 : Entry := ⟨(.moment .q (.raw [3,2,2])),red17755,fun _ _ => by code_refl⟩
def entry988 : Entry := ⟨(.moment .q (.raw [3,2])),red17766,fun _ _ => by code_refl⟩
def entry989 : Entry := ⟨(.moment .q (.raw [3,3])),(.mul .one (.sub (.mul .one (.add red16967 red16971)) red11385)),fun _ _ => by code_refl⟩
def red17780 : Term Key := (.mul .one (.sub (.mul .one (.add red16052 red16056)) red11389))
def entry990 : Entry := ⟨(.moment .q (.raw [3,4])),red17780,fun _ _ => by code_refl⟩
def entry991 : Entry := ⟨(.moment .q (.raw [3])),(.mul .one (.sub (.mul .one red17496) red2589)),fun _ _ => by code_refl⟩
def entry992 : Entry := ⟨(.moment .q (.raw [4,1,1,1,1])),red17416,fun _ _ => by code_refl⟩
def entry993 : Entry := ⟨(.moment .q (.raw [4,1,1,1])),red17491,fun _ _ => by code_refl⟩
def entry994 : Entry := ⟨(.moment .q (.raw [4,1,1,2])),red17622,fun _ _ => by code_refl⟩
def entry995 : Entry := ⟨(.moment .q (.raw [4,1,1])),red17631,fun _ _ => by code_refl⟩
def entry996 : Entry := ⟨(.moment .q (.raw [4,1,2])),red17669,fun _ _ => by code_refl⟩
def entry997 : Entry := ⟨(.moment .q (.raw [4,1,3])),red17713,fun _ _ => by code_refl⟩
def entry998 : Entry := ⟨(.moment .q (.raw [4,1])),red17719,fun _ _ => by code_refl⟩
def entry999 : Entry := ⟨(.moment .q (.raw [4,2,2])),red17758,fun _ _ => by code_refl⟩
def entry1000 : Entry := ⟨(.moment .q (.raw [4,2])),red17769,fun _ _ => by code_refl⟩
def entry1001 : Entry := ⟨(.moment .q (.raw [4,3])),red17780,fun _ _ => by code_refl⟩
def entry1002 : Entry := ⟨(.moment .q (.raw [4,4])),(.mul .one (.sub (.mul .one (.add red11843 red11849)) red11398)),fun _ _ => by code_refl⟩
def entry1003 : Entry := ⟨(.moment .q (.raw [4])),(.mul .one (.sub (.mul .one red17425) red11400)),fun _ _ => by code_refl⟩
def entry1004 : Entry := ⟨(.moment .q (.raw [])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 0)) .one) .zero)) (.mul .one (.mul .one red2310)))),fun _ _ => by code_refl⟩
def entry1005 : Entry := ⟨(.moment .q (.square .J .J)),(.mul .one (.add red11434 red11008)),fun _ _ => by code_refl⟩
def red17800 : Term Key := (.mul .one (.add red11440 red11012))
def entry1006 : Entry := ⟨(.moment .q (.square .J .U)),red17800,fun _ _ => by code_refl⟩
def entry1007 : Entry := ⟨(.moment .q (.square .U .J)),red17800,fun _ _ => by code_refl⟩
def entry1008 : Entry := ⟨(.moment .q (.square .U .U)),(.mul .one (.add red11446 red11016)),fun _ _ => by code_refl⟩
def red17805 : Term Key := (.mul .one (.mul .one (.atom Dict.k91)))
def red17808 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red3342) (.mul (.arg (.name .B)) red17805))
def entry1009 : Entry := ⟨(.moment .t (.field .J [1])),(.mul .one red17808),fun _ _ => by code_refl⟩
def red17812 : Term Key := (.mul .one (.mul .one (.atom Dict.k98)))
def red17815 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red3364) (.mul (.arg (.name .B)) red17812))
def entry1010 : Entry := ⟨(.moment .t (.field .J [2])),(.mul .one red17815),fun _ _ => by code_refl⟩
def red17819 : Term Key := (.mul .one (.mul .one (.atom Dict.k106)))
def red17822 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red3374) (.mul (.arg (.name .B)) red17819))
def entry1011 : Entry := ⟨(.moment .t (.field .J [3])),(.mul .one red17822),fun _ _ => by code_refl⟩
def entry1012 : Entry := ⟨(.moment .t (.raw [1,1])),(.mul .one red2374),fun _ _ => by code_refl⟩
def entry1013 : Entry := ⟨(.moment .t (.raw [1])),(.mul .one red2543),fun _ _ => by code_refl⟩
def entry1014 : Entry := ⟨(.moment .t (.raw [2])),(.mul .one red2755),fun _ _ => by code_refl⟩
def entry1015 : Entry := ⟨(.moment .t (.raw [3])),(.mul .one red2816),fun _ _ => by code_refl⟩
def entry1016 : Entry := ⟨(.moment .t (.raw [])),(.mul .one red2557),fun _ _ => by code_refl⟩
def red17831 : Term Key := (.mul .one (.mul .one (.atom Dict.k162)))
def entry1017 : Entry := ⟨(.moment .v (.field .J [1,1,1,1])),(.mul .one (.sub red3252 red17831)),fun _ _ => by code_refl⟩
def red17836 : Term Key := (.mul .one (.mul .one (.atom Dict.k145)))
def entry1018 : Entry := ⟨(.moment .v (.field .J [1,1,1])),(.mul .one (.sub red3280 red17836)),fun _ _ => by code_refl⟩
def red17841 : Term Key := (.mul .one (.mul .one (.atom Dict.k192)))
def red17843 : Term Key := (.mul .one (.sub red3290 red17841))
def entry1019 : Entry := ⟨(.moment .v (.field .J [1,1,2])),red17843,fun _ _ => by code_refl⟩
def red17846 : Term Key := (.mul .one (.mul .one (.atom Dict.k123)))
def entry1020 : Entry := ⟨(.moment .v (.field .J [1,1])),(.mul .one (.sub red3308 red17846)),fun _ _ => by code_refl⟩
def red17851 : Term Key := (.mul .one (.mul .one (.atom Dict.k146)))
def red17853 : Term Key := (.mul .one (.sub red3318 red17851))
def entry1021 : Entry := ⟨(.moment .v (.field .J [1,2])),red17853,fun _ _ => by code_refl⟩
def red17856 : Term Key := (.mul .one (.mul .one (.atom Dict.k193)))
def entry1022 : Entry := ⟨(.moment .v (.field .J [1,3])),(.mul .one (.sub red3328 red17856)),fun _ _ => by code_refl⟩
def entry1023 : Entry := ⟨(.moment .v (.field .J [1])),(.mul .one (.sub red3342 red17805)),fun _ _ => by code_refl⟩
def entry1024 : Entry := ⟨(.moment .v (.field .J [2,1,1])),red17843,fun _ _ => by code_refl⟩
def entry1025 : Entry := ⟨(.moment .v (.field .J [2,1])),red17853,fun _ _ => by code_refl⟩
def red17863 : Term Key := (.mul .one (.mul .one (.atom Dict.k194)))
def entry1026 : Entry := ⟨(.moment .v (.field .J [2,2])),(.mul .one (.sub red3354 red17863)),fun _ _ => by code_refl⟩
def entry1027 : Entry := ⟨(.moment .v (.field .J [2])),(.mul .one (.sub red3364 red17812)),fun _ _ => by code_refl⟩
def entry1028 : Entry := ⟨(.moment .v (.field .J [3])),(.mul .one (.sub red3374 red17819)),fun _ _ => by code_refl⟩
def red17872 : Term Key := (.mul .one (.mul .one (.atom Dict.k195)))
def entry1029 : Entry := ⟨(.moment .v (.field .J [4])),(.mul .one (.sub red3384 red17872)),fun _ _ => by code_refl⟩
def entry1030 : Entry := ⟨(.moment .v (.field .J [])),(.mul .one (.sub red3411 red11134)),fun _ _ => by code_refl⟩
def red17879 : Term Key := (.mul .one (.mul .one (.atom Dict.k161)))
def entry1031 : Entry := ⟨(.moment .v (.field .U [1,1,1,1])),(.mul .one (.sub red3609 red17879)),fun _ _ => by code_refl⟩
def red17884 : Term Key := (.mul .one (.mul .one (.atom Dict.k143)))
def entry1032 : Entry := ⟨(.moment .v (.field .U [1,1,1])),(.mul .one (.sub red3630 red17884)),fun _ _ => by code_refl⟩
def red17889 : Term Key := (.mul .one (.mul .one (.atom Dict.k188)))
def red17891 : Term Key := (.mul .one (.sub red3642 red17889))
def entry1033 : Entry := ⟨(.moment .v (.field .U [1,1,2])),red17891,fun _ _ => by code_refl⟩
def red17894 : Term Key := (.mul .one (.mul .one (.atom Dict.k121)))
def entry1034 : Entry := ⟨(.moment .v (.field .U [1,1])),(.mul .one (.sub red3658 red17894)),fun _ _ => by code_refl⟩
def red17899 : Term Key := (.mul .one (.mul .one (.atom Dict.k144)))
def red17901 : Term Key := (.mul .one (.sub red3670 red17899))
def entry1035 : Entry := ⟨(.moment .v (.field .U [1,2])),red17901,fun _ _ => by code_refl⟩
def red17904 : Term Key := (.mul .one (.mul .one (.atom Dict.k189)))
def entry1036 : Entry := ⟨(.moment .v (.field .U [1,3])),(.mul .one (.sub red3682 red17904)),fun _ _ => by code_refl⟩
def red17909 : Term Key := (.mul .one (.mul .one (.atom Dict.k89)))
def entry1037 : Entry := ⟨(.moment .v (.field .U [1])),(.mul .one (.sub red3696 red17909)),fun _ _ => by code_refl⟩
def entry1038 : Entry := ⟨(.moment .v (.field .U [2,1,1])),red17891,fun _ _ => by code_refl⟩
def entry1039 : Entry := ⟨(.moment .v (.field .U [2,1])),red17901,fun _ _ => by code_refl⟩
def red17914 : Term Key := (.mul .one (.mul .one (.atom Dict.k190)))
def entry1040 : Entry := ⟨(.moment .v (.field .U [2,2])),(.mul .one (.sub red3709 red17914)),fun _ _ => by code_refl⟩
def red17919 : Term Key := (.mul .one (.mul .one (.atom Dict.k96)))
def entry1041 : Entry := ⟨(.moment .v (.field .U [2])),(.mul .one (.sub red3721 red17919)),fun _ _ => by code_refl⟩
def red17924 : Term Key := (.mul .one (.mul .one (.atom Dict.k104)))
def entry1042 : Entry := ⟨(.moment .v (.field .U [3])),(.mul .one (.sub red3733 red17924)),fun _ _ => by code_refl⟩
def red17929 : Term Key := (.mul .one (.mul .one (.atom Dict.k191)))
def entry1043 : Entry := ⟨(.moment .v (.field .U [4])),(.mul .one (.sub red3745 red17929)),fun _ _ => by code_refl⟩
def entry1044 : Entry := ⟨(.moment .v (.field .U [])),(.mul .one (.sub red3759 red11180)),fun _ _ => by code_refl⟩
def red17942 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k147))) (.mul .one (.atom Dict.k163))) (.arg (.name .m))))
def red17946 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k133))) (.mul .one (.atom Dict.k171))) (.arg (.name .m))))
def red17950 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k131))) (.mul .one (.atom Dict.k170))) (.arg (.name .m))))
def red17954 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k28))) (.mul .one (.atom Dict.k169))) (.arg (.name .m))))
def red17958 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k18) red272) (.mul .one (.atom Dict.k25))) (.mul .one (.atom Dict.k168))) (.arg (.name .m))))
def red17962 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k19) red272) (.mul .one (.atom Dict.k22))) (.mul .one (.atom Dict.k167))) (.arg (.name .m))))
def red17966 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k148) red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k166))) (.arg (.name .m))))
def red17971 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k164) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k165))) (.arg (.name .m)))) .zero)

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup13
