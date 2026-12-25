module

public import Vendor.Erdos1020General.CodeReflexive

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/CodeLookup00.lean -/
section FileCodeLookup00
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def entry0 : Entry := ⟨Dict.k302,(.atom Dict.k302),fun _ _ => by code_refl⟩
def red4 : Term Key := (.mul .one (.mul .one (.atom Dict.k380)))
def entry1 : Entry := ⟨Dict.k380,(.mul .one red4),fun _ _ => by code_refl⟩
def red8 : Term Key := (.mul .one (.mul .one (.atom Dict.k376)))
def entry2 : Entry := ⟨Dict.k376,(.mul .one red8),fun _ _ => by code_refl⟩
def red12 : Term Key := (.mul .one (.mul .one (.atom Dict.k378)))
def entry3 : Entry := ⟨Dict.k378,(.mul .one red12),fun _ _ => by code_refl⟩
def red16 : Term Key := (.mul .one (.mul .one (.atom Dict.k374)))
def entry4 : Entry := ⟨Dict.k374,(.mul .one red16),fun _ _ => by code_refl⟩
def red20 : Term Key := (.mul .one (.mul .one (.atom Dict.k371)))
def entry5 : Entry := ⟨Dict.k371,(.mul .one red20),fun _ _ => by code_refl⟩
def red24 : Term Key := (.mul .one (.mul .one (.atom Dict.k367)))
def entry6 : Entry := ⟨Dict.k367,(.mul .one red24),fun _ _ => by code_refl⟩
def red28 : Term Key := (.mul .one (.mul .one (.atom Dict.k369)))
def entry7 : Entry := ⟨Dict.k369,(.mul .one red28),fun _ _ => by code_refl⟩
def red32 : Term Key := (.mul .one (.mul .one (.atom Dict.k365)))
def entry8 : Entry := ⟨Dict.k365,(.mul .one red32),fun _ _ => by code_refl⟩
def red36 : Term Key := (.mul .one (.mul .one (.atom Dict.k364)))
def entry9 : Entry := ⟨Dict.k364,(.mul .one red36),fun _ _ => by code_refl⟩
def red40 : Term Key := (.mul .one (.mul .one (.atom Dict.k362)))
def entry10 : Entry := ⟨Dict.k362,(.mul .one red40),fun _ _ => by code_refl⟩
def red44 : Term Key := (.mul .one (.mul .one (.atom Dict.k363)))
def entry11 : Entry := ⟨Dict.k363,(.mul .one red44),fun _ _ => by code_refl⟩
def red48 : Term Key := (.mul .one (.mul .one (.atom Dict.k359)))
def entry12 : Entry := ⟨Dict.k359,(.mul .one red48),fun _ _ => by code_refl⟩
def red52 : Term Key := (.mul .one (.mul .one (.atom Dict.k360)))
def entry13 : Entry := ⟨Dict.k360,(.mul .one red52),fun _ _ => by code_refl⟩
def red56 : Term Key := (.mul .one (.mul .one (.atom Dict.k278)))
def entry14 : Entry := ⟨Dict.k278,(.mul .one red56),fun _ _ => by code_refl⟩
def entry15 : Entry := ⟨(.bin .d 0 0 (.raw [2,1,1])),(.mul .one red44),fun _ _ => by code_refl⟩
def entry16 : Entry := ⟨(.bin .d 0 0 (.raw [2,1])),(.mul .one red52),fun _ _ => by code_refl⟩
def red60 : Term Key := (.mul .one (.mul .one (.atom Dict.k361)))
def entry17 : Entry := ⟨Dict.k361,(.mul .one red60),fun _ _ => by code_refl⟩
def red64 : Term Key := (.mul .one (.mul .one (.atom Dict.k284)))
def entry18 : Entry := ⟨Dict.k284,(.mul .one red64),fun _ _ => by code_refl⟩
def red68 : Term Key := (.mul .one (.mul .one (.atom Dict.k290)))
def entry19 : Entry := ⟨Dict.k290,(.mul .one red68),fun _ _ => by code_refl⟩
def red72 : Term Key := (.mul .one (.mul .one (.atom Dict.k296)))
def entry20 : Entry := ⟨Dict.k296,(.mul .one red72),fun _ _ => by code_refl⟩
def red77 : Term Key := (.mul .one (.mul .one (.sub .one (.atom Dict.k267))))
def entry21 : Entry := ⟨(.bin .d 0 0 (.raw [])),(.mul .one red77),fun _ _ => by code_refl⟩
def red81 : Term Key := (.mul .one (.mul .one (.atom Dict.k384)))
def entry22 : Entry := ⟨Dict.k384,(.mul .one red81),fun _ _ => by code_refl⟩
def red85 : Term Key := (.mul .one (.mul .one (.atom Dict.k382)))
def entry23 : Entry := ⟨Dict.k382,(.mul .one red85),fun _ _ => by code_refl⟩
def entry24 : Entry := ⟨(.bin .d 0 0 (.square .U .J)),(.mul .one red85),fun _ _ => by code_refl⟩
def red89 : Term Key := (.mul .one (.mul .one (.atom Dict.k373)))
def entry25 : Entry := ⟨Dict.k373,(.mul .one red89),fun _ _ => by code_refl⟩
def red93 : Term Key := (.mul .one (.mul .one (.atom Dict.k406)))
def entry26 : Entry := ⟨Dict.k406,(.mul .one red93),fun _ _ => by code_refl⟩
def red97 : Term Key := (.mul .one (.mul .one (.atom Dict.k402)))
def entry27 : Entry := ⟨Dict.k402,(.mul .one red97),fun _ _ => by code_refl⟩
def red101 : Term Key := (.mul .one (.mul .one (.atom Dict.k404)))
def entry28 : Entry := ⟨Dict.k404,(.mul .one red101),fun _ _ => by code_refl⟩
def red105 : Term Key := (.mul .one (.mul .one (.atom Dict.k400)))
def entry29 : Entry := ⟨Dict.k400,(.mul .one red105),fun _ _ => by code_refl⟩
def red109 : Term Key := (.mul .one (.mul .one (.atom Dict.k397)))
def entry30 : Entry := ⟨Dict.k397,(.mul .one red109),fun _ _ => by code_refl⟩
def red113 : Term Key := (.mul .one (.mul .one (.atom Dict.k393)))
def entry31 : Entry := ⟨Dict.k393,(.mul .one red113),fun _ _ => by code_refl⟩
def red117 : Term Key := (.mul .one (.mul .one (.atom Dict.k395)))
def entry32 : Entry := ⟨Dict.k395,(.mul .one red117),fun _ _ => by code_refl⟩
def red121 : Term Key := (.mul .one (.mul .one (.atom Dict.k391)))
def entry33 : Entry := ⟨Dict.k391,(.mul .one red121),fun _ _ => by code_refl⟩
def red125 : Term Key := (.mul .one (.mul .one (.atom Dict.k269)))
def entry34 : Entry := ⟨(.bin .d 1 0 (.raw [0])),(.mul (.mul (.arg (.name .r)) .one) red125),fun _ _ => by code_refl⟩
def red131 : Term Key := (.mul .one (.mul .one (.atom Dict.k390)))
def entry35 : Entry := ⟨Dict.k390,(.mul .one red131),fun _ _ => by code_refl⟩
def red135 : Term Key := (.mul .one (.mul .one (.atom Dict.k388)))
def entry36 : Entry := ⟨Dict.k388,(.mul .one red135),fun _ _ => by code_refl⟩
def red139 : Term Key := (.mul .one (.mul .one (.atom Dict.k389)))
def entry37 : Entry := ⟨Dict.k389,(.mul .one red139),fun _ _ => by code_refl⟩
def red143 : Term Key := (.mul .one (.mul .one (.atom Dict.k385)))
def entry38 : Entry := ⟨Dict.k385,(.mul .one red143),fun _ _ => by code_refl⟩
def red147 : Term Key := (.mul .one (.mul .one (.atom Dict.k386)))
def entry39 : Entry := ⟨Dict.k386,(.mul .one red147),fun _ _ => by code_refl⟩
def red151 : Term Key := (.mul .one (.mul .one (.atom Dict.k280)))
def entry40 : Entry := ⟨Dict.k280,(.mul .one red151),fun _ _ => by code_refl⟩
def entry41 : Entry := ⟨(.bin .d 1 0 (.raw [2,1,1])),(.mul .one red139),fun _ _ => by code_refl⟩
def entry42 : Entry := ⟨(.bin .d 1 0 (.raw [2,1])),(.mul .one red147),fun _ _ => by code_refl⟩
def red155 : Term Key := (.mul .one (.mul .one (.atom Dict.k387)))
def entry43 : Entry := ⟨Dict.k387,(.mul .one red155),fun _ _ => by code_refl⟩
def red159 : Term Key := (.mul .one (.mul .one (.atom Dict.k286)))
def entry44 : Entry := ⟨Dict.k286,(.mul .one red159),fun _ _ => by code_refl⟩
def entry45 : Entry := ⟨Dict.k292,(.mul .one (.mul .one (.mul .one (.atom Dict.k292)))),fun _ _ => by code_refl⟩
def entry46 : Entry := ⟨Dict.k298,(.mul .one (.mul .one (.mul .one (.atom Dict.k298)))),fun _ _ => by code_refl⟩
def entry47 : Entry := ⟨(.bin .d 1 0 (.raw [])),(.mul .one red125),fun _ _ => by code_refl⟩
def red172 : Term Key := (.mul .one (.mul .one (.atom Dict.k410)))
def entry48 : Entry := ⟨Dict.k410,(.mul .one red172),fun _ _ => by code_refl⟩
def red176 : Term Key := (.mul .one (.mul .one (.atom Dict.k408)))
def entry49 : Entry := ⟨Dict.k408,(.mul .one red176),fun _ _ => by code_refl⟩
def entry50 : Entry := ⟨(.bin .d 1 0 (.square .U .J)),(.mul .one red176),fun _ _ => by code_refl⟩
def red180 : Term Key := (.mul .one (.mul .one (.atom Dict.k399)))
def entry51 : Entry := ⟨Dict.k399,(.mul .one red180),fun _ _ => by code_refl⟩
def red184 : Term Key := (.mul .one (.mul .one (.atom Dict.k430)))
def entry52 : Entry := ⟨Dict.k430,(.mul .one red184),fun _ _ => by code_refl⟩
def red188 : Term Key := (.mul .one (.mul .one (.atom Dict.k417)))
def entry53 : Entry := ⟨Dict.k417,(.mul .one red188),fun _ _ => by code_refl⟩
def red192 : Term Key := (.mul .one (.mul .one (.atom Dict.k428)))
def entry54 : Entry := ⟨Dict.k428,(.mul .one red192),fun _ _ => by code_refl⟩
def red196 : Term Key := (.mul .one (.mul .one (.atom Dict.k415)))
def entry55 : Entry := ⟨Dict.k415,(.mul .one red196),fun _ _ => by code_refl⟩
def red200 : Term Key := (.mul .one (.mul .one (.atom Dict.k426)))
def entry56 : Entry := ⟨Dict.k426,(.mul .one red200),fun _ _ => by code_refl⟩
def red204 : Term Key := (.mul .one (.mul .one (.atom Dict.k413)))
def entry57 : Entry := ⟨Dict.k413,(.mul .one red204),fun _ _ => by code_refl⟩
def red208 : Term Key := (.mul .one (.mul .one (.atom Dict.k425)))
def entry58 : Entry := ⟨Dict.k425,(.mul .one red208),fun _ _ => by code_refl⟩
def red212 : Term Key := (.mul .one (.mul .one (.atom Dict.k411)))
def entry59 : Entry := ⟨Dict.k411,(.mul .one red212),fun _ _ => by code_refl⟩
def entry60 : Entry := ⟨(.bin .d 1 1 (.raw [2,1])),(.mul .one red208),fun _ _ => by code_refl⟩
def red216 : Term Key := (.mul .one (.mul .one (.atom Dict.k412)))
def entry61 : Entry := ⟨Dict.k412,(.mul .one red216),fun _ _ => by code_refl⟩
def red220 : Term Key := (.mul .one (.mul .one (.atom Dict.k281)))
def entry62 : Entry := ⟨Dict.k281,(.mul .one red220),fun _ _ => by code_refl⟩
def red224 : Term Key := (.mul .one (.mul .one (.atom Dict.k424)))
def entry63 : Entry := ⟨Dict.k424,(.mul .one red224),fun _ _ => by code_refl⟩
def red228 : Term Key := (.mul .one (.mul .one (.atom Dict.k422)))
def entry64 : Entry := ⟨Dict.k422,(.mul .one red228),fun _ _ => by code_refl⟩
def red232 : Term Key := (.mul .one (.mul .one (.atom Dict.k420)))
def entry65 : Entry := ⟨Dict.k420,(.mul .one red232),fun _ _ => by code_refl⟩
def red236 : Term Key := (.mul .one (.mul .one (.atom Dict.k418)))
def entry66 : Entry := ⟨Dict.k418,(.mul .one red236),fun _ _ => by code_refl⟩
def red240 : Term Key := (.mul .one (.mul .one (.atom Dict.k419)))
def entry67 : Entry := ⟨Dict.k419,(.mul .one red240),fun _ _ => by code_refl⟩
def red244 : Term Key := (.mul .one (.mul .one (.atom Dict.k287)))
def entry68 : Entry := ⟨Dict.k287,(.mul .one red244),fun _ _ => by code_refl⟩
def red248 : Term Key := (.mul .one (.mul .one (.atom Dict.k431)))
def entry69 : Entry := ⟨Dict.k431,(.mul .one red248),fun _ _ => by code_refl⟩
def red252 : Term Key := (.mul .one (.mul .one (.atom Dict.k293)))
def entry70 : Entry := ⟨Dict.k293,(.mul .one red252),fun _ _ => by code_refl⟩
def red256 : Term Key := (.mul .one (.mul .one (.atom Dict.k299)))
def entry71 : Entry := ⟨Dict.k299,(.mul .one red256),fun _ _ => by code_refl⟩
def red263 : Term Key := (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 0)) .one) .zero)) red77)
def entry72 : Entry := ⟨(.bin .g 0 0 (.raw [0])),(.mul (.mul (.arg (.name .r)) .one) red263),fun _ _ => by code_refl⟩
def red272 : Term Key := (.div (.mul (.arg (.name .r)) (.sub (.arg (.name .N)) (.arg (.name .r)))) (.mul (.arg (.name .N)) (.sub (.arg (.name .N)) .one)))
def red273 : Term Key := (.div (.sub .zero (.atom Dict.k263)) red272)
def red280 : Term Key := (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 1)) (.sub (.mul red273 .one) .zero)) .zero)) red56)
def entry73 : Entry := ⟨(.bin .g 0 0 (.raw [1])),(.mul .one red280),fun _ _ => by code_refl⟩
def red285 : Term Key := (.div (.sub (.atom Dict.k1) (.atom Dict.k266)) red272)
def red289 : Term Key := (.add (.mul (.arg (.prob .tail .here 1)) (.sub (.mul red285 .one) .zero)) .zero)
def entry74 : Entry := ⟨(.bin .g 0 0 (.raw [2])),(.mul .one (.sub (.mul .one red289) red64)),fun _ _ => by code_refl⟩
def red296 : Term Key := (.div (.sub (.atom Dict.k16) (.atom Dict.k273)) red272)
def red300 : Term Key := (.add (.mul (.arg (.prob .tail .here 1)) (.sub (.mul red296 .one) .zero)) .zero)
def entry75 : Entry := ⟨(.bin .g 0 0 (.raw [3])),(.mul .one (.sub (.mul .one red300) red68)),fun _ _ => by code_refl⟩
def red307 : Term Key := (.div (.sub (.atom Dict.k17) (.atom Dict.k274)) red272)
def red311 : Term Key := (.add (.mul (.arg (.prob .tail .here 1)) (.sub (.mul red307 .one) .zero)) .zero)
def entry76 : Entry := ⟨(.bin .g 0 0 (.raw [4])),(.mul .one (.sub (.mul .one red311) red72)),fun _ _ => by code_refl⟩
def entry77 : Entry := ⟨(.bin .g 0 0 (.raw [])),(.mul .one red263),fun _ _ => by code_refl⟩
def red321 : Term Key := (.div (.mul red272 (.arg (.name .m))) (.mul red272 (.arg (.name .m))))
def red320 : Term Key := (.add (.mul (.arg (.prob .tail .prev 0)) .one) .zero)
def red325 : Term Key := (.sub (.mul .one (.add (.mul red321 red320) .zero)) red125)
def entry78 : Entry := ⟨(.bin .g 1 0 (.raw [0])),(.mul (.mul (.arg (.name .r)) .one) red325),fun _ _ => by code_refl⟩
def red329 : Term Key := (.add (.mul (.arg (.prob .tail .prev 1)) (.sub (.mul red273 .one) .zero)) .zero)
def red331 : Term Key := (.div (.atom Dict.k263) (.mul red272 (.arg (.name .m))))
def red333 : Term Key := (.add (.mul red331 red320) .zero)
def red336 : Term Key := (.sub (.mul .one (.add (.mul red321 red329) red333)) red151)
def entry79 : Entry := ⟨(.bin .g 1 0 (.raw [1])),(.mul .one red336),fun _ _ => by code_refl⟩
def red339 : Term Key := (.add (.mul (.arg (.prob .tail .prev 1)) (.sub (.mul red285 .one) .zero)) .zero)
def red341 : Term Key := (.div (.atom Dict.k266) (.mul red272 (.arg (.name .m))))
def red343 : Term Key := (.add (.mul red341 red320) .zero)
def red346 : Term Key := (.sub (.mul .one (.add (.mul red321 red339) red343)) red159)
def entry80 : Entry := ⟨(.bin .g 1 0 (.raw [2])),(.mul .one red346),fun _ _ => by code_refl⟩
def entry81 : Entry := ⟨(.bin .g 1 0 (.raw [])),(.mul .one red325),fun _ _ => by code_refl⟩
def entry82 : Entry := ⟨(.bin .g 1 1 (.raw [])),(.mul .one (.sub (.mul .one red333) red220)),fun _ _ => by code_refl⟩
def entry83 : Entry := ⟨(.bin .g 1 2 (.raw [])),(.mul .one (.sub (.mul .one red343) red244)),fun _ _ => by code_refl⟩
def red357 : Term Key := (.mul .one (.mul .one (.atom Dict.k440)))
def entry84 : Entry := ⟨Dict.k440,(.mul .one red357),fun _ _ => by code_refl⟩
def red361 : Term Key := (.mul .one (.mul .one (.atom Dict.k438)))
def entry85 : Entry := ⟨Dict.k438,(.mul .one red361),fun _ _ => by code_refl⟩
def red365 : Term Key := (.mul .one (.mul .one (.atom Dict.k439)))
def entry86 : Entry := ⟨Dict.k439,(.mul .one red365),fun _ _ => by code_refl⟩
def red369 : Term Key := (.mul .one (.mul .one (.atom Dict.k437)))
def entry87 : Entry := ⟨Dict.k437,(.mul .one red369),fun _ _ => by code_refl⟩
def red373 : Term Key := (.mul .one (.mul .one (.atom Dict.k435)))
def entry88 : Entry := ⟨Dict.k435,(.mul .one red373),fun _ _ => by code_refl⟩
def red377 : Term Key := (.mul .one (.mul .one (.atom Dict.k433)))
def entry89 : Entry := ⟨Dict.k433,(.mul .one red377),fun _ _ => by code_refl⟩
def red381 : Term Key := (.mul .one (.mul .one (.atom Dict.k434)))
def entry90 : Entry := ⟨Dict.k434,(.mul .one red381),fun _ _ => by code_refl⟩
def red385 : Term Key := (.mul .one (.mul .one (.atom Dict.k432)))
def entry91 : Entry := ⟨Dict.k432,(.mul .one red385),fun _ _ => by code_refl⟩
def red389 : Term Key := (.mul .one (.mul .one (.atom Dict.k268)))
def entry92 : Entry := ⟨(.bin .h 0 0 (.raw [0])),(.mul (.mul (.arg (.rank .prev)) .one) red389),fun _ _ => by code_refl⟩
def red395 : Term Key := (.mul .one (.mul .one (.atom Dict.k313)))
def entry93 : Entry := ⟨Dict.k313,(.mul .one red395),fun _ _ => by code_refl⟩
def red399 : Term Key := (.mul .one (.mul .one (.atom Dict.k310)))
def entry94 : Entry := ⟨Dict.k310,(.mul .one red399),fun _ _ => by code_refl⟩
def red403 : Term Key := (.mul .one (.mul .one (.atom Dict.k311)))
def entry95 : Entry := ⟨Dict.k311,(.mul .one red403),fun _ _ => by code_refl⟩
def red407 : Term Key := (.mul .one (.mul .one (.atom Dict.k307)))
def entry96 : Entry := ⟨Dict.k307,(.mul .one red407),fun _ _ => by code_refl⟩
def red411 : Term Key := (.mul .one (.mul .one (.atom Dict.k308)))
def entry97 : Entry := ⟨Dict.k308,(.mul .one red411),fun _ _ => by code_refl⟩
def entry98 : Entry := ⟨Dict.k312,(.mul .one (.mul .one (.mul .one (.atom Dict.k312)))),fun _ _ => by code_refl⟩
def red419 : Term Key := (.mul .one (.mul .one (.atom Dict.k279)))
def entry99 : Entry := ⟨Dict.k279,(.mul .one red419),fun _ _ => by code_refl⟩
def entry100 : Entry := ⟨(.bin .h 0 0 (.raw [2,1,1])),(.mul .one red403),fun _ _ => by code_refl⟩
def entry101 : Entry := ⟨(.bin .h 0 0 (.raw [2,1])),(.mul .one red411),fun _ _ => by code_refl⟩
def red423 : Term Key := (.mul .one (.mul .one (.atom Dict.k309)))
def entry102 : Entry := ⟨Dict.k309,(.mul .one red423),fun _ _ => by code_refl⟩
def red427 : Term Key := (.mul .one (.mul .one (.atom Dict.k285)))
def entry103 : Entry := ⟨Dict.k285,(.mul .one red427),fun _ _ => by code_refl⟩
def entry104 : Entry := ⟨Dict.k291,(.mul .one (.mul .one (.mul .one (.atom Dict.k291)))),fun _ _ => by code_refl⟩
def entry105 : Entry := ⟨Dict.k297,(.mul .one (.mul .one (.mul .one (.atom Dict.k297)))),fun _ _ => by code_refl⟩
def entry106 : Entry := ⟨(.bin .h 0 0 (.raw [])),(.mul .one red389),fun _ _ => by code_refl⟩
def red440 : Term Key := (.mul .one (.mul .one (.atom Dict.k442)))
def entry107 : Entry := ⟨Dict.k442,(.mul .one red440),fun _ _ => by code_refl⟩
def red444 : Term Key := (.mul .one (.mul .one (.atom Dict.k441)))
def entry108 : Entry := ⟨Dict.k441,(.mul .one red444),fun _ _ => by code_refl⟩
def entry109 : Entry := ⟨(.bin .h 0 0 (.square .U .J)),(.mul .one red444),fun _ _ => by code_refl⟩
def red448 : Term Key := (.mul .one (.mul .one (.atom Dict.k436)))
def entry110 : Entry := ⟨Dict.k436,(.mul .one red448),fun _ _ => by code_refl⟩
def red452 : Term Key := (.mul .one (.mul .one (.atom Dict.k451)))
def entry111 : Entry := ⟨Dict.k451,(.mul .one red452),fun _ _ => by code_refl⟩
def red456 : Term Key := (.mul .one (.mul .one (.atom Dict.k449)))
def entry112 : Entry := ⟨Dict.k449,(.mul .one red456),fun _ _ => by code_refl⟩
def red460 : Term Key := (.mul .one (.mul .one (.atom Dict.k450)))
def entry113 : Entry := ⟨Dict.k450,(.mul .one red460),fun _ _ => by code_refl⟩
def red464 : Term Key := (.mul .one (.mul .one (.atom Dict.k448)))
def entry114 : Entry := ⟨Dict.k448,(.mul .one red464),fun _ _ => by code_refl⟩
def red468 : Term Key := (.mul .one (.mul .one (.atom Dict.k446)))
def entry115 : Entry := ⟨Dict.k446,(.mul .one red468),fun _ _ => by code_refl⟩
def red472 : Term Key := (.mul .one (.mul .one (.atom Dict.k444)))
def entry116 : Entry := ⟨Dict.k444,(.mul .one red472),fun _ _ => by code_refl⟩

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup00

/- Erdos1020General/CodeLookup01.lean -/
section FileCodeLookup01
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red476 : Term Key := (.mul .one (.mul .one (.atom Dict.k445)))
def entry117 : Entry := ⟨Dict.k445,(.mul .one red476),fun _ _ => by code_refl⟩
def red480 : Term Key := (.mul .one (.mul .one (.atom Dict.k443)))
def entry118 : Entry := ⟨Dict.k443,(.mul .one red480),fun _ _ => by code_refl⟩
def red484 : Term Key := (.mul .one (.sub .one (.atom Dict.k270)))
def entry119 : Entry := ⟨(.bin .h 1 0 (.raw [0])),(.mul (.mul (.arg (.rank .prev)) .one) (.mul .one red484)),fun _ _ => by code_refl⟩
def red489 : Term Key := (.mul .one (.mul .one (.atom Dict.k339)))
def entry120 : Entry := ⟨Dict.k339,(.mul .one red489),fun _ _ => by code_refl⟩
def red493 : Term Key := (.mul .one (.mul .one (.atom Dict.k332)))
def entry121 : Entry := ⟨Dict.k332,(.mul .one red493),fun _ _ => by code_refl⟩
def red497 : Term Key := (.mul .one (.mul .one (.atom Dict.k334)))
def entry122 : Entry := ⟨Dict.k334,(.mul .one red497),fun _ _ => by code_refl⟩
def red501 : Term Key := (.mul .one (.mul .one (.atom Dict.k325)))
def entry123 : Entry := ⟨Dict.k325,(.mul .one red501),fun _ _ => by code_refl⟩
def red505 : Term Key := (.mul .one (.mul .one (.atom Dict.k327)))
def entry124 : Entry := ⟨Dict.k327,(.mul .one red505),fun _ _ => by code_refl⟩
def entry125 : Entry := ⟨Dict.k335,(.mul .one (.mul .one (.mul .one (.atom Dict.k335)))),fun _ _ => by code_refl⟩
def red513 : Term Key := (.mul .one (.mul .one (.atom Dict.k282)))
def entry126 : Entry := ⟨Dict.k282,(.mul .one red513),fun _ _ => by code_refl⟩
def entry127 : Entry := ⟨(.bin .h 1 0 (.raw [2,1,1])),(.mul .one red497),fun _ _ => by code_refl⟩
def entry128 : Entry := ⟨(.bin .h 1 0 (.raw [2,1])),(.mul .one red505),fun _ _ => by code_refl⟩
def red517 : Term Key := (.mul .one (.mul .one (.atom Dict.k330)))
def entry129 : Entry := ⟨Dict.k330,(.mul .one red517),fun _ _ => by code_refl⟩
def red521 : Term Key := (.mul .one (.mul .one (.atom Dict.k288)))
def entry130 : Entry := ⟨Dict.k288,(.mul .one red521),fun _ _ => by code_refl⟩
def red525 : Term Key := (.mul .one (.mul .one (.atom Dict.k294)))
def entry131 : Entry := ⟨Dict.k294,(.mul .one red525),fun _ _ => by code_refl⟩
def red529 : Term Key := (.mul .one (.mul .one (.atom Dict.k300)))
def entry132 : Entry := ⟨Dict.k300,(.mul .one red529),fun _ _ => by code_refl⟩
def entry133 : Entry := ⟨(.bin .h 1 0 (.raw [])),(.mul .one (.mul .one red484)),fun _ _ => by code_refl⟩
def red534 : Term Key := (.mul .one (.mul .one (.atom Dict.k453)))
def entry134 : Entry := ⟨Dict.k453,(.mul .one red534),fun _ _ => by code_refl⟩
def red538 : Term Key := (.mul .one (.mul .one (.atom Dict.k452)))
def entry135 : Entry := ⟨Dict.k452,(.mul .one red538),fun _ _ => by code_refl⟩
def entry136 : Entry := ⟨(.bin .h 1 0 (.square .U .J)),(.mul .one red538),fun _ _ => by code_refl⟩
def red542 : Term Key := (.mul .one (.mul .one (.atom Dict.k447)))
def entry137 : Entry := ⟨Dict.k447,(.mul .one red542),fun _ _ => by code_refl⟩
def red546 : Term Key := (.mul .one (.mul .one (.atom Dict.k459)))
def entry138 : Entry := ⟨Dict.k459,(.mul .one red546),fun _ _ => by code_refl⟩
def red550 : Term Key := (.mul .one (.mul .one (.atom Dict.k455)))
def entry139 : Entry := ⟨Dict.k455,(.mul .one red550),fun _ _ => by code_refl⟩
def red554 : Term Key := (.mul .one (.mul .one (.atom Dict.k458)))
def entry140 : Entry := ⟨Dict.k458,(.mul .one red554),fun _ _ => by code_refl⟩
def red558 : Term Key := (.mul .one (.mul .one (.atom Dict.k454)))
def entry141 : Entry := ⟨Dict.k454,(.mul .one red558),fun _ _ => by code_refl⟩
def red562 : Term Key := (.mul .one (.mul .one (.atom Dict.k340)))
def entry142 : Entry := ⟨Dict.k340,(.mul .one red562),fun _ _ => by code_refl⟩
def red566 : Term Key := (.mul .one (.mul .one (.atom Dict.k333)))
def entry143 : Entry := ⟨Dict.k333,(.mul .one red566),fun _ _ => by code_refl⟩
def red570 : Term Key := (.mul .one (.mul .one (.atom Dict.k338)))
def entry144 : Entry := ⟨Dict.k338,(.mul .one red570),fun _ _ => by code_refl⟩
def red574 : Term Key := (.mul .one (.mul .one (.atom Dict.k326)))
def entry145 : Entry := ⟨Dict.k326,(.mul .one red574),fun _ _ => by code_refl⟩
def entry146 : Entry := ⟨(.bin .h 1 1 (.raw [2,1])),(.mul .one red570),fun _ _ => by code_refl⟩
def red578 : Term Key := (.mul .one (.mul .one (.atom Dict.k329)))
def entry147 : Entry := ⟨Dict.k329,(.mul .one red578),fun _ _ => by code_refl⟩
def entry148 : Entry := ⟨Dict.k356,(.mul .one (.mul .one (.mul .one (.atom Dict.k356)))),fun _ _ => by code_refl⟩
def red586 : Term Key := (.mul .one (.mul .one (.atom Dict.k283)))
def entry149 : Entry := ⟨Dict.k283,(.mul .one red586),fun _ _ => by code_refl⟩
def red590 : Term Key := (.mul .one (.mul .one (.atom Dict.k457)))
def entry150 : Entry := ⟨Dict.k457,(.mul .one red590),fun _ _ => by code_refl⟩
def red594 : Term Key := (.mul .one (.mul .one (.atom Dict.k456)))
def entry151 : Entry := ⟨Dict.k456,(.mul .one red594),fun _ _ => by code_refl⟩
def red598 : Term Key := (.mul .one (.mul .one (.atom Dict.k337)))
def entry152 : Entry := ⟨Dict.k337,(.mul .one red598),fun _ _ => by code_refl⟩
def red602 : Term Key := (.mul .one (.mul .one (.atom Dict.k328)))
def entry153 : Entry := ⟨Dict.k328,(.mul .one red602),fun _ _ => by code_refl⟩
def red606 : Term Key := (.mul .one (.mul .one (.atom Dict.k331)))
def entry154 : Entry := ⟨Dict.k331,(.mul .one red606),fun _ _ => by code_refl⟩
def red610 : Term Key := (.mul .one (.mul .one (.atom Dict.k289)))
def entry155 : Entry := ⟨Dict.k289,(.mul .one red610),fun _ _ => by code_refl⟩
def red614 : Term Key := (.mul .one (.mul .one (.atom Dict.k336)))
def entry156 : Entry := ⟨Dict.k336,(.mul .one red614),fun _ _ => by code_refl⟩
def red618 : Term Key := (.mul .one (.mul .one (.atom Dict.k295)))
def entry157 : Entry := ⟨Dict.k295,(.mul .one red618),fun _ _ => by code_refl⟩
def red622 : Term Key := (.mul .one (.mul .one (.atom Dict.k301)))
def entry158 : Entry := ⟨Dict.k301,(.mul .one red622),fun _ _ => by code_refl⟩
def red626 : Term Key := (.mul .one (.mul .one (.atom Dict.k468)))
def entry159 : Entry := ⟨Dict.k468,(.mul .one red626),fun _ _ => by code_refl⟩
def red630 : Term Key := (.mul .one (.mul .one (.atom Dict.k466)))
def entry160 : Entry := ⟨Dict.k466,(.mul .one red630),fun _ _ => by code_refl⟩
def red634 : Term Key := (.mul .one (.mul .one (.atom Dict.k467)))
def entry161 : Entry := ⟨Dict.k467,(.mul .one red634),fun _ _ => by code_refl⟩
def red638 : Term Key := (.mul .one (.mul .one (.atom Dict.k465)))
def entry162 : Entry := ⟨Dict.k465,(.mul .one red638),fun _ _ => by code_refl⟩
def red642 : Term Key := (.mul .one (.mul .one (.atom Dict.k463)))
def entry163 : Entry := ⟨Dict.k463,(.mul .one red642),fun _ _ => by code_refl⟩
def red646 : Term Key := (.mul .one (.mul .one (.atom Dict.k461)))
def entry164 : Entry := ⟨Dict.k461,(.mul .one red646),fun _ _ => by code_refl⟩
def red650 : Term Key := (.mul .one (.mul .one (.atom Dict.k462)))
def entry165 : Entry := ⟨Dict.k462,(.mul .one red650),fun _ _ => by code_refl⟩
def red654 : Term Key := (.mul .one (.mul .one (.atom Dict.k460)))
def entry166 : Entry := ⟨Dict.k460,(.mul .one red654),fun _ _ => by code_refl⟩
def red658 : Term Key := (.mul .one (.mul .one (.atom Dict.k470)))
def entry167 : Entry := ⟨Dict.k470,(.mul .one red658),fun _ _ => by code_refl⟩
def red662 : Term Key := (.mul .one (.mul .one (.atom Dict.k469)))
def entry168 : Entry := ⟨Dict.k469,(.mul .one red662),fun _ _ => by code_refl⟩
def red666 : Term Key := (.mul .one (.mul .one (.atom Dict.k464)))
def entry169 : Entry := ⟨Dict.k464,(.mul .one red666),fun _ _ => by code_refl⟩
def red670 : Term Key := (.mul .one (.mul .one (.atom Dict.k479)))
def entry170 : Entry := ⟨Dict.k479,(.mul .one red670),fun _ _ => by code_refl⟩
def red674 : Term Key := (.mul .one (.mul .one (.atom Dict.k477)))
def entry171 : Entry := ⟨Dict.k477,(.mul .one red674),fun _ _ => by code_refl⟩
def red678 : Term Key := (.mul .one (.mul .one (.atom Dict.k478)))
def entry172 : Entry := ⟨Dict.k478,(.mul .one red678),fun _ _ => by code_refl⟩
def red682 : Term Key := (.mul .one (.mul .one (.atom Dict.k476)))
def entry173 : Entry := ⟨Dict.k476,(.mul .one red682),fun _ _ => by code_refl⟩
def red686 : Term Key := (.mul .one (.mul .one (.atom Dict.k474)))
def entry174 : Entry := ⟨Dict.k474,(.mul .one red686),fun _ _ => by code_refl⟩
def red690 : Term Key := (.mul .one (.mul .one (.atom Dict.k472)))
def entry175 : Entry := ⟨Dict.k472,(.mul .one red690),fun _ _ => by code_refl⟩
def red694 : Term Key := (.mul .one (.mul .one (.atom Dict.k473)))
def entry176 : Entry := ⟨Dict.k473,(.mul .one red694),fun _ _ => by code_refl⟩
def red698 : Term Key := (.mul .one (.mul .one (.atom Dict.k471)))
def entry177 : Entry := ⟨Dict.k471,(.mul .one red698),fun _ _ => by code_refl⟩
def red702 : Term Key := (.mul .one (.mul .one (.atom Dict.k481)))
def entry178 : Entry := ⟨Dict.k481,(.mul .one red702),fun _ _ => by code_refl⟩
def red706 : Term Key := (.mul .one (.mul .one (.atom Dict.k480)))
def entry179 : Entry := ⟨Dict.k480,(.mul .one red706),fun _ _ => by code_refl⟩
def red710 : Term Key := (.mul .one (.mul .one (.atom Dict.k475)))
def entry180 : Entry := ⟨Dict.k475,(.mul .one red710),fun _ _ => by code_refl⟩
def red714 : Term Key := (.mul .one (.mul .one (.atom Dict.k487)))
def entry181 : Entry := ⟨Dict.k487,(.mul .one red714),fun _ _ => by code_refl⟩
def red718 : Term Key := (.mul .one (.mul .one (.atom Dict.k483)))
def entry182 : Entry := ⟨Dict.k483,(.mul .one red718),fun _ _ => by code_refl⟩
def red722 : Term Key := (.mul .one (.mul .one (.atom Dict.k486)))
def entry183 : Entry := ⟨Dict.k486,(.mul .one red722),fun _ _ => by code_refl⟩
def red726 : Term Key := (.mul .one (.mul .one (.atom Dict.k482)))
def entry184 : Entry := ⟨Dict.k482,(.mul .one red726),fun _ _ => by code_refl⟩
def red730 : Term Key := (.mul .one (.mul .one (.atom Dict.k485)))
def entry185 : Entry := ⟨Dict.k485,(.mul .one red730),fun _ _ => by code_refl⟩
def red734 : Term Key := (.mul .one (.mul .one (.atom Dict.k484)))
def entry186 : Entry := ⟨Dict.k484,(.mul .one red734),fun _ _ => by code_refl⟩
def red738 : Term Key := (.mul .one (.mul .one (.atom Dict.k379)))
def entry187 : Entry := ⟨Dict.k379,(.mul .one red738),fun _ _ => by code_refl⟩
def red742 : Term Key := (.mul .one (.mul .one (.atom Dict.k375)))
def entry188 : Entry := ⟨Dict.k375,(.mul .one red742),fun _ _ => by code_refl⟩
def red746 : Term Key := (.mul .one (.mul .one (.atom Dict.k377)))
def entry189 : Entry := ⟨Dict.k377,(.mul .one red746),fun _ _ => by code_refl⟩
def red750 : Term Key := (.mul .one (.mul .one (.atom Dict.k304)))
def entry190 : Entry := ⟨Dict.k304,(.mul .one red750),fun _ _ => by code_refl⟩
def red754 : Term Key := (.mul .one (.mul .one (.atom Dict.k370)))
def entry191 : Entry := ⟨Dict.k370,(.mul .one red754),fun _ _ => by code_refl⟩
def red758 : Term Key := (.mul .one (.mul .one (.atom Dict.k366)))
def entry192 : Entry := ⟨Dict.k366,(.mul .one red758),fun _ _ => by code_refl⟩
def red762 : Term Key := (.mul .one (.mul .one (.atom Dict.k368)))
def entry193 : Entry := ⟨Dict.k368,(.mul .one red762),fun _ _ => by code_refl⟩
def red766 : Term Key := (.mul .one (.mul .one (.atom Dict.k303)))
def entry194 : Entry := ⟨Dict.k303,(.mul .one red766),fun _ _ => by code_refl⟩
def red770 : Term Key := (.mul .one (.mul .one (.atom Dict.k383)))
def entry195 : Entry := ⟨Dict.k383,(.mul .one red770),fun _ _ => by code_refl⟩
def red774 : Term Key := (.mul .one (.mul .one (.atom Dict.k381)))
def entry196 : Entry := ⟨Dict.k381,(.mul .one red774),fun _ _ => by code_refl⟩
def red778 : Term Key := (.mul .one (.mul .one (.atom Dict.k372)))
def entry197 : Entry := ⟨Dict.k372,(.mul .one red778),fun _ _ => by code_refl⟩
def red782 : Term Key := (.mul .one (.mul .one (.atom Dict.k405)))
def entry198 : Entry := ⟨Dict.k405,(.mul .one red782),fun _ _ => by code_refl⟩
def red786 : Term Key := (.mul .one (.mul .one (.atom Dict.k401)))
def entry199 : Entry := ⟨Dict.k401,(.mul .one red786),fun _ _ => by code_refl⟩
def red790 : Term Key := (.mul .one (.mul .one (.atom Dict.k403)))
def entry200 : Entry := ⟨Dict.k403,(.mul .one red790),fun _ _ => by code_refl⟩
def red794 : Term Key := (.mul .one (.mul .one (.atom Dict.k306)))
def entry201 : Entry := ⟨Dict.k306,(.mul .one red794),fun _ _ => by code_refl⟩
def red798 : Term Key := (.mul .one (.mul .one (.atom Dict.k396)))
def entry202 : Entry := ⟨Dict.k396,(.mul .one red798),fun _ _ => by code_refl⟩
def red802 : Term Key := (.mul .one (.mul .one (.atom Dict.k392)))
def entry203 : Entry := ⟨Dict.k392,(.mul .one red802),fun _ _ => by code_refl⟩
def red806 : Term Key := (.mul .one (.mul .one (.atom Dict.k394)))
def entry204 : Entry := ⟨Dict.k394,(.mul .one red806),fun _ _ => by code_refl⟩
def red810 : Term Key := (.mul .one (.mul .one (.atom Dict.k305)))
def entry205 : Entry := ⟨Dict.k305,(.mul .one red810),fun _ _ => by code_refl⟩
def red814 : Term Key := (.mul .one (.mul .one (.atom Dict.k409)))
def entry206 : Entry := ⟨Dict.k409,(.mul .one red814),fun _ _ => by code_refl⟩
def red818 : Term Key := (.mul .one (.mul .one (.atom Dict.k407)))
def entry207 : Entry := ⟨Dict.k407,(.mul .one red818),fun _ _ => by code_refl⟩
def red822 : Term Key := (.mul .one (.mul .one (.atom Dict.k398)))
def entry208 : Entry := ⟨Dict.k398,(.mul .one red822),fun _ _ => by code_refl⟩
def red826 : Term Key := (.mul .one (.mul .one (.atom Dict.k429)))
def entry209 : Entry := ⟨Dict.k429,(.mul .one red826),fun _ _ => by code_refl⟩
def red830 : Term Key := (.mul .one (.mul .one (.atom Dict.k416)))
def entry210 : Entry := ⟨Dict.k416,(.mul .one red830),fun _ _ => by code_refl⟩
def red834 : Term Key := (.mul .one (.mul .one (.atom Dict.k427)))
def entry211 : Entry := ⟨Dict.k427,(.mul .one red834),fun _ _ => by code_refl⟩
def red838 : Term Key := (.mul .one (.mul .one (.atom Dict.k414)))
def entry212 : Entry := ⟨Dict.k414,(.mul .one red838),fun _ _ => by code_refl⟩
def red842 : Term Key := (.mul .one (.mul .one (.atom Dict.k423)))
def entry213 : Entry := ⟨Dict.k423,(.mul .one red842),fun _ _ => by code_refl⟩
def red846 : Term Key := (.mul .one (.mul .one (.atom Dict.k421)))
def entry214 : Entry := ⟨Dict.k421,(.mul .one red846),fun _ _ => by code_refl⟩
def entry215 : Entry := ⟨(.bin .q 0 0 (.field .J [1,1])),(.mul .one (.sub red626 red357)),fun _ _ => by code_refl⟩
def entry216 : Entry := ⟨(.bin .q 0 0 (.field .J [1])),(.mul .one (.sub red630 red361)),fun _ _ => by code_refl⟩
def entry217 : Entry := ⟨(.bin .q 0 0 (.field .J [2])),(.mul .one (.sub red634 red365)),fun _ _ => by code_refl⟩
def entry218 : Entry := ⟨(.bin .q 0 0 (.field .J [])),(.mul .one (.sub red638 red369)),fun _ _ => by code_refl⟩
def entry219 : Entry := ⟨(.bin .q 0 0 (.field .U [1,1])),(.mul .one (.sub red642 red373)),fun _ _ => by code_refl⟩
def entry220 : Entry := ⟨(.bin .q 0 0 (.field .U [1])),(.mul .one (.sub red646 red377)),fun _ _ => by code_refl⟩
def entry221 : Entry := ⟨(.bin .q 0 0 (.field .U [2])),(.mul .one (.sub red650 red381)),fun _ _ => by code_refl⟩
def entry222 : Entry := ⟨(.bin .q 0 0 (.field .U [])),(.mul .one (.sub red654 red385)),fun _ _ => by code_refl⟩
def red886 : Term Key := (.sub (.mul red273 (.sub (.mul red273 .one) .zero)) (.add (.sub (.mul red285 .one) .zero) .zero))
def red870 : Term Key := (.add (.sub (.mul red296 .one) .zero) .zero)
def red879 : Term Key := (.sub (.mul red285 (.sub (.mul red273 .one) .zero)) red870)
def red871 : Term Key := (.sub (.mul red273 (.sub (.mul red285 .one) .zero)) red870)
def red893 : Term Key := (.sub (.mul red273 red886) (.add red879 (.add red871 .zero)))
def red865 : Term Key := (.add (.sub (.mul red307 .one) .zero) .zero)
def red877 : Term Key := (.sub (.mul red296 (.sub (.mul red273 .one) .zero)) red865)
def red866 : Term Key := (.sub (.mul red273 (.sub (.mul red296 .one) .zero)) red865)
def red889 : Term Key := (.sub (.mul red285 red886) (.add red877 (.add red866 .zero)))
def red868 : Term Key := (.sub (.mul red285 (.sub (.mul red285 .one) .zero)) red865)
def red883 : Term Key := (.sub (.mul red273 red879) (.add red877 (.add red868 .zero)))
def red875 : Term Key := (.sub (.mul red273 red871) (.add red868 (.add red866 .zero)))
def red898 : Term Key := (.sub (.mul red273 red893) (.add red889 (.add red883 (.add red875 .zero))))
def red903 : Term Key := (.mul (.arg (.prob .tail .prev 3)) red883)
def red904 : Term Key := (.mul (.arg (.prob .tail .prev 3)) red875)
def red907 : Term Key := (.mul (.arg (.prob .tail .prev 2)) red868)
def red908 : Term Key := (.mul (.arg (.prob .tail .prev 2)) red866)
def red910 : Term Key := (.add (.mul (.arg (.prob .tail .prev 1)) (.sub (.mul red307 .one) .zero)) .zero)
def red914 : Term Key := (.add red904 (.add red907 (.add red908 (.add red908 red910))))
def red924 : Term Key := (.add (.mul (.arg (.prob .tail .prev 4)) red898) (.add (.mul (.arg (.prob .tail .prev 3)) red889) (.add red903 (.add red904 (.add red903 (.add (.mul (.arg (.prob .tail .prev 2)) red877) (.add red907 (.add red904 (.add red907 (.add red908 red914))))))))))
def entry223 : Entry := ⟨(.bin .q 0 0 (.raw [1,1,1,1])),(.mul .one (.sub (.mul .one red924) red395)),fun _ _ => by code_refl⟩
def red930 : Term Key := (.mul (.arg (.prob .tail .prev 2)) red871)
def red933 : Term Key := (.add red930 (.add (.mul (.arg (.prob .tail .prev 1)) (.sub (.mul red296 .one) .zero)) .zero))
def red936 : Term Key := (.add (.mul (.arg (.prob .tail .prev 3)) red893) (.add (.mul (.arg (.prob .tail .prev 2)) red879) (.add red930 red933)))
def entry224 : Entry := ⟨(.bin .q 0 0 (.raw [1,1,1])),(.mul .one (.sub (.mul .one red936) red399)),fun _ _ => by code_refl⟩
def red942 : Term Key := (.mul .one (.sub (.mul .one red914) red403))
def entry225 : Entry := ⟨(.bin .q 0 0 (.raw [1,1,2])),red942,fun _ _ => by code_refl⟩
def red944 : Term Key := (.add (.mul (.arg (.prob .tail .prev 2)) red886) red339)

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup01

/- Erdos1020General/CodeLookup02.lean -/
section FileCodeLookup02
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def entry226 : Entry := ⟨(.bin .q 0 0 (.raw [1,1])),(.mul .one (.sub (.mul .one red944) red407)),fun _ _ => by code_refl⟩
def red950 : Term Key := (.mul .one (.sub (.mul .one red933) red411))
def entry227 : Entry := ⟨(.bin .q 0 0 (.raw [1,2])),red950,fun _ _ => by code_refl⟩
def entry228 : Entry := ⟨(.bin .q 0 0 (.raw [1])),(.mul .one (.sub (.mul .one red329) red419)),fun _ _ => by code_refl⟩
def entry229 : Entry := ⟨(.bin .q 0 0 (.raw [2,1,1])),red942,fun _ _ => by code_refl⟩
def entry230 : Entry := ⟨(.bin .q 0 0 (.raw [2,1])),red950,fun _ _ => by code_refl⟩
def entry231 : Entry := ⟨(.bin .q 0 0 (.raw [2,2])),(.mul .one (.sub (.mul .one (.add red907 red910)) red423)),fun _ _ => by code_refl⟩
def entry232 : Entry := ⟨(.bin .q 0 0 (.raw [2])),(.mul .one (.sub (.mul .one red339) red427)),fun _ _ => by code_refl⟩
def entry233 : Entry := ⟨(.bin .q 0 0 (.raw [])),(.mul .one (.sub (.mul .one red320) red389)),fun _ _ => by code_refl⟩
def entry234 : Entry := ⟨(.bin .q 0 0 (.square .J .J)),(.mul .one (.sub red658 red440)),fun _ _ => by code_refl⟩
def entry235 : Entry := ⟨(.bin .q 0 0 (.square .J .U)),(.mul .one (.sub red662 red444)),fun _ _ => by code_refl⟩
def entry236 : Entry := ⟨(.bin .q 0 0 (.square .U .J)),(.mul .one (.sub red662 red444)),fun _ _ => by code_refl⟩
def entry237 : Entry := ⟨(.bin .q 0 0 (.square .U .U)),(.mul .one (.sub red666 red448)),fun _ _ => by code_refl⟩
def entry238 : Entry := ⟨(.bin .q 1 0 (.field .J [1,1])),(.mul .one (.sub red670 red452)),fun _ _ => by code_refl⟩
def entry239 : Entry := ⟨(.bin .q 1 0 (.field .J [1])),(.mul .one (.sub red674 red456)),fun _ _ => by code_refl⟩
def entry240 : Entry := ⟨(.bin .q 1 0 (.field .J [2])),(.mul .one (.sub red678 red460)),fun _ _ => by code_refl⟩
def entry241 : Entry := ⟨(.bin .q 1 0 (.field .J [])),(.mul .one (.sub red682 red464)),fun _ _ => by code_refl⟩
def entry242 : Entry := ⟨(.bin .q 1 0 (.field .U [1,1])),(.mul .one (.sub red686 red468)),fun _ _ => by code_refl⟩
def entry243 : Entry := ⟨(.bin .q 1 0 (.field .U [1])),(.mul .one (.sub red690 red472)),fun _ _ => by code_refl⟩
def entry244 : Entry := ⟨(.bin .q 1 0 (.field .U [2])),(.mul .one (.sub red694 red476)),fun _ _ => by code_refl⟩
def entry245 : Entry := ⟨(.bin .q 1 0 (.field .U [])),(.mul .one (.sub red698 red480)),fun _ _ => by code_refl⟩
def red988 : Term Key := (.add (.mul (.arg (.prob .tail .two 0)) .one) .zero)
def red992 : Term Key := (.sub (.mul .one (.add (.mul red321 red988) .zero)) (.mul .one red484))
def entry246 : Entry := ⟨(.bin .q 1 0 (.raw [0])),(.mul (.mul (.arg (.rank .prev)) .one) red992),fun _ _ => by code_refl⟩
def red1015 : Term Key := (.mul (.arg (.prob .tail .two 3)) red883)
def red1016 : Term Key := (.mul (.arg (.prob .tail .two 3)) red875)
def red1018 : Term Key := (.mul (.arg (.prob .tail .two 2)) red868)
def red1019 : Term Key := (.mul (.arg (.prob .tail .two 2)) red866)
def red1021 : Term Key := (.add (.mul (.arg (.prob .tail .two 1)) (.sub (.mul red307 .one) .zero)) .zero)
def red1025 : Term Key := (.add red1016 (.add red1018 (.add red1019 (.add red1019 red1021))))
def red1005 : Term Key := (.mul (.arg (.prob .tail .two 2)) red871)
def red1007 : Term Key := (.add (.mul (.arg (.prob .tail .two 1)) (.sub (.mul red296 .one) .zero)) .zero)
def red1011 : Term Key := (.add (.mul (.arg (.prob .tail .two 3)) red893) (.add (.mul (.arg (.prob .tail .two 2)) red879) (.add red1005 (.add red1005 red1007))))
def red1000 : Term Key := (.add (.mul (.arg (.prob .tail .two 1)) (.sub (.mul red285 .one) .zero)) .zero)
def red1001 : Term Key := (.add (.mul (.arg (.prob .tail .two 2)) red886) red1000)
def red1039 : Term Key := (.div (.atom Dict.k273) (.mul red272 (.arg (.name .m))))
def red996 : Term Key := (.add (.mul (.arg (.prob .tail .two 1)) (.sub (.mul red273 .one) .zero)) .zero)
def red1041 : Term Key := (.div (.atom Dict.k274) (.mul red272 (.arg (.name .m))))
def red1043 : Term Key := (.add (.mul red1041 red988) .zero)
def red1044 : Term Key := (.add (.mul red1039 red996) red1043)
def red1046 : Term Key := (.add (.mul red341 red1001) (.add (.mul red1039 red996) red1044))
def red1050 : Term Key := (.add (.mul red331 red1011) (.add (.mul red341 red1001) (.add (.mul red341 red1001) (.add (.mul red1039 red996) red1046))))
def red1058 : Term Key := (.add (.mul red321 (.add (.mul (.arg (.prob .tail .two 4)) red898) (.add (.mul (.arg (.prob .tail .two 3)) red889) (.add red1015 (.add red1016 (.add red1015 (.add (.mul (.arg (.prob .tail .two 2)) red877) (.add red1018 (.add red1016 (.add red1018 (.add red1019 red1025))))))))))) (.add (.mul red331 red1011) (.add (.mul red331 red1011) (.add (.mul red341 red1001) (.add (.mul red331 red1011) (.add (.mul red341 red1001) (.add (.mul red341 red1001) (.add (.mul red1039 red996) red1050))))))))
def entry247 : Entry := ⟨(.bin .q 1 0 (.raw [1,1,1,1])),(.mul .one (.sub (.mul .one red1058) red489)),fun _ _ => by code_refl⟩
def red1066 : Term Key := (.add (.mul red1039 red988) .zero)
def red1067 : Term Key := (.add (.mul red341 red996) red1066)
def red1069 : Term Key := (.add (.mul red331 red1001) (.add (.mul red341 red996) red1067))
def entry248 : Entry := ⟨(.bin .q 1 0 (.raw [1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul red321 red1011) (.add (.mul red331 red1001) (.add (.mul red331 red1001) (.add (.mul red341 red996) red1069))))) red493)),fun _ _ => by code_refl⟩
def red1078 : Term Key := (.mul red331 (.add red1005 red1007))
def red1080 : Term Key := (.add (.mul red341 red1000) red1043)
def red1082 : Term Key := (.add red1078 (.add (.mul red1039 red996) red1080))
def red1089 : Term Key := (.mul .one (.sub (.mul .one (.add (.mul red321 red1025) (.add (.mul red341 red1001) (.add red1078 (.add (.mul red1039 red996) red1082))))) red497))
def entry249 : Entry := ⟨(.bin .q 1 0 (.raw [1,1,2])),red1089,fun _ _ => by code_refl⟩
def red1093 : Term Key := (.add (.mul red341 red988) .zero)
def red1094 : Term Key := (.add (.mul red331 red996) red1093)
def entry250 : Entry := ⟨(.bin .q 1 0 (.raw [1,1])),(.mul .one (.sub (.mul .one (.add (.mul red321 red1001) (.add (.mul red331 red996) red1094))) red501)),fun _ _ => by code_refl⟩
def red1102 : Term Key := (.add (.mul red331 red1000) red1066)
def red1107 : Term Key := (.mul .one (.sub (.mul .one (.add (.mul red321 (.add red1005 red1007)) (.add (.mul red341 red996) red1102))) red505))
def entry251 : Entry := ⟨(.bin .q 1 0 (.raw [1,2])),red1107,fun _ _ => by code_refl⟩
def red1110 : Term Key := (.add (.mul red331 red988) .zero)
def entry252 : Entry := ⟨(.bin .q 1 0 (.raw [1])),(.mul .one (.sub (.mul .one (.add (.mul red321 red996) red1110)) red513)),fun _ _ => by code_refl⟩
def entry253 : Entry := ⟨(.bin .q 1 0 (.raw [2,1,1])),red1089,fun _ _ => by code_refl⟩
def entry254 : Entry := ⟨(.bin .q 1 0 (.raw [2,1])),red1107,fun _ _ => by code_refl⟩
def entry255 : Entry := ⟨(.bin .q 1 0 (.raw [2,2])),(.mul .one (.sub (.mul .one (.add (.mul red321 (.add red1018 red1021)) (.add (.mul red341 red1000) red1080))) red517)),fun _ _ => by code_refl⟩
def entry256 : Entry := ⟨(.bin .q 1 0 (.raw [2])),(.mul .one (.sub (.mul .one (.add (.mul red321 red1000) red1093)) red521)),fun _ _ => by code_refl⟩
def entry257 : Entry := ⟨(.bin .q 1 0 (.raw [3])),(.mul .one (.sub (.mul .one (.add (.mul red321 red1007) red1066)) red525)),fun _ _ => by code_refl⟩
def entry258 : Entry := ⟨(.bin .q 1 0 (.raw [4])),(.mul .one (.sub (.mul .one (.add (.mul red321 red1021) red1043)) red529)),fun _ _ => by code_refl⟩
def entry259 : Entry := ⟨(.bin .q 1 0 (.raw [])),(.mul .one red992),fun _ _ => by code_refl⟩
def entry260 : Entry := ⟨(.bin .q 1 0 (.square .J .J)),(.mul .one (.sub red702 red534)),fun _ _ => by code_refl⟩
def entry261 : Entry := ⟨(.bin .q 1 0 (.square .J .U)),(.mul .one (.sub red706 red538)),fun _ _ => by code_refl⟩
def entry262 : Entry := ⟨(.bin .q 1 0 (.square .U .J)),(.mul .one (.sub red706 red538)),fun _ _ => by code_refl⟩
def entry263 : Entry := ⟨(.bin .q 1 0 (.square .U .U)),(.mul .one (.sub red710 red542)),fun _ _ => by code_refl⟩
def entry264 : Entry := ⟨(.bin .q 1 1 (.field .J [1])),(.mul .one (.sub red714 red546)),fun _ _ => by code_refl⟩
def entry265 : Entry := ⟨(.bin .q 1 1 (.field .J [])),(.mul .one (.sub red718 red550)),fun _ _ => by code_refl⟩
def entry266 : Entry := ⟨(.bin .q 1 1 (.field .U [1])),(.mul .one (.sub red722 red554)),fun _ _ => by code_refl⟩
def entry267 : Entry := ⟨(.bin .q 1 1 (.field .U [])),(.mul .one (.sub red726 red558)),fun _ _ => by code_refl⟩
def entry268 : Entry := ⟨(.bin .q 1 1 (.raw [1,1,1])),(.mul .one (.sub (.mul .one red1050) red562)),fun _ _ => by code_refl⟩
def entry269 : Entry := ⟨(.bin .q 1 1 (.raw [1,1])),(.mul .one (.sub (.mul .one red1069) red566)),fun _ _ => by code_refl⟩
def red1160 : Term Key := (.mul .one (.sub (.mul .one red1082) red570))
def entry270 : Entry := ⟨(.bin .q 1 1 (.raw [1,2])),red1160,fun _ _ => by code_refl⟩
def entry271 : Entry := ⟨(.bin .q 1 1 (.raw [1])),(.mul .one (.sub (.mul .one red1094) red574)),fun _ _ => by code_refl⟩
def entry272 : Entry := ⟨(.bin .q 1 1 (.raw [2,1])),red1160,fun _ _ => by code_refl⟩
def entry273 : Entry := ⟨(.bin .q 1 1 (.raw [2])),(.mul .one (.sub (.mul .one red1102) red578)),fun _ _ => by code_refl⟩
def entry274 : Entry := ⟨(.bin .q 1 1 (.raw [])),(.mul .one (.sub (.mul .one red1110) red586)),fun _ _ => by code_refl⟩
def entry275 : Entry := ⟨(.bin .q 1 2 (.field .J [])),(.mul .one (.sub red730 red590)),fun _ _ => by code_refl⟩
def entry276 : Entry := ⟨(.bin .q 1 2 (.field .U [])),(.mul .one (.sub red734 red594)),fun _ _ => by code_refl⟩
def entry277 : Entry := ⟨(.bin .q 1 2 (.raw [1,1])),(.mul .one (.sub (.mul .one red1046) red598)),fun _ _ => by code_refl⟩
def entry278 : Entry := ⟨(.bin .q 1 2 (.raw [1])),(.mul .one (.sub (.mul .one red1067) red602)),fun _ _ => by code_refl⟩
def entry279 : Entry := ⟨(.bin .q 1 2 (.raw [2])),(.mul .one (.sub (.mul .one red1080) red606)),fun _ _ => by code_refl⟩
def entry280 : Entry := ⟨(.bin .q 1 2 (.raw [])),(.mul .one (.sub (.mul .one red1093) red610)),fun _ _ => by code_refl⟩
def entry281 : Entry := ⟨(.bin .q 1 3 (.raw [1])),(.mul .one (.sub (.mul .one red1044) red614)),fun _ _ => by code_refl⟩
def entry282 : Entry := ⟨(.bin .q 1 3 (.raw [])),(.mul .one (.sub (.mul .one red1066) red618)),fun _ _ => by code_refl⟩
def entry283 : Entry := ⟨(.bin .q 1 4 (.raw [])),(.mul .one (.sub (.mul .one red1043) red622)),fun _ _ => by code_refl⟩
def red1197 : Term Key := (.mul .one (.mul .one (.atom Dict.k322)))
def entry284 : Entry := ⟨(.bin .v 0 0 (.field .J [1,1])),(.mul .one (.sub (.sub red738 red4) red1197)),fun _ _ => by code_refl⟩
def red1203 : Term Key := (.mul .one (.mul .one (.atom Dict.k320)))
def entry285 : Entry := ⟨(.bin .v 0 0 (.field .J [1])),(.mul .one (.sub (.sub red742 red8) red1203)),fun _ _ => by code_refl⟩
def red1209 : Term Key := (.mul .one (.mul .one (.atom Dict.k321)))
def entry286 : Entry := ⟨(.bin .v 0 0 (.field .J [2])),(.mul .one (.sub (.sub red746 red12) red1209)),fun _ _ => by code_refl⟩
def red1215 : Term Key := (.mul .one (.mul .one (.atom Dict.k319)))
def entry287 : Entry := ⟨(.bin .v 0 0 (.field .J [])),(.mul .one (.sub (.sub red750 red16) red1215)),fun _ _ => by code_refl⟩
def red1221 : Term Key := (.mul .one (.mul .one (.atom Dict.k317)))
def entry288 : Entry := ⟨(.bin .v 0 0 (.field .U [1,1])),(.mul .one (.sub (.sub red754 red20) red1221)),fun _ _ => by code_refl⟩
def red1227 : Term Key := (.mul .one (.mul .one (.atom Dict.k315)))
def entry289 : Entry := ⟨(.bin .v 0 0 (.field .U [1])),(.mul .one (.sub (.sub red758 red24) red1227)),fun _ _ => by code_refl⟩
def red1233 : Term Key := (.mul .one (.mul .one (.atom Dict.k316)))
def entry290 : Entry := ⟨(.bin .v 0 0 (.field .U [2])),(.mul .one (.sub (.sub red762 red28) red1233)),fun _ _ => by code_refl⟩
def red1239 : Term Key := (.mul .one (.mul .one (.atom Dict.k314)))
def entry291 : Entry := ⟨(.bin .v 0 0 (.field .U [])),(.mul .one (.sub (.sub red766 red32) red1239)),fun _ _ => by code_refl⟩
def red1247 : Term Key := (.mul (.arg (.prob .tail .here 3)) red883)
def red1248 : Term Key := (.mul (.arg (.prob .tail .here 3)) red875)
def red1251 : Term Key := (.mul (.arg (.prob .tail .here 2)) red868)
def red1252 : Term Key := (.mul (.arg (.prob .tail .here 2)) red866)
def red1256 : Term Key := (.add red1248 (.add red1251 (.add red1252 (.add red1252 red311))))
def red1271 : Term Key := (.div (.sub (.mul red272 (.arg (.name .N))) (.mul red272 (.arg (.name .m)))) red272)
def red1276 : Term Key := (.mul (.add (.arg (.name .m)) .one) (.sub (.arg (.name .r)) .one))
def red1277 : Term Key := (.sub red1276 (.arg (.rank .prev)))
def red1281 : Term Key := (.div (.sub (.mul red273 (.mul .one (.atom Dict.k310))) (.mul .one (.atom Dict.k313))) red1277)
def red1284 : Term Key := (.div (.sub (.mul red285 (.mul .one (.atom Dict.k307))) (.mul .one (.atom Dict.k311))) red1277)
def red1287 : Term Key := (.div (.sub (.mul red296 (.mul .one (.atom Dict.k279))) (.mul .one (.atom Dict.k312))) red1277)
def red1291 : Term Key := (.add (.div (.sub (.mul red307 (.mul .one (.atom Dict.k268))) (.mul .one (.atom Dict.k297))) red1277) .zero)
def red1307 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k313))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k313))) red1277) (.add red1281 (.add red1281 (.add red1284 (.add red1281 (.add red1284 (.add red1284 (.add red1287 (.add red1281 (.add red1284 (.add red1284 (.add red1287 (.add red1284 (.add red1287 (.add red1287 red1291))))))))))))))))
def entry292 : Entry := ⟨(.bin .v 0 0 (.raw [1,1,1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 4)) red898) (.add (.mul (.arg (.prob .tail .here 3)) red889) (.add red1247 (.add red1248 (.add red1247 (.add (.mul (.arg (.prob .tail .here 2)) red877) (.add red1251 (.add red1248 (.add red1251 (.add red1252 red1256))))))))))) red36) red1307)),fun _ _ => by code_refl⟩
def red1313 : Term Key := (.mul (.arg (.prob .tail .here 2)) red871)
def red1325 : Term Key := (.div (.sub (.mul red273 (.mul .one (.atom Dict.k307))) (.mul .one (.atom Dict.k310))) red1277)
def red1328 : Term Key := (.div (.sub (.mul red285 (.mul .one (.atom Dict.k279))) (.mul .one (.atom Dict.k308))) red1277)
def red1332 : Term Key := (.add (.div (.sub (.mul red296 (.mul .one (.atom Dict.k268))) (.mul .one (.atom Dict.k291))) red1277) .zero)
def red1340 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k310))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k310))) red1277) (.add red1325 (.add red1325 (.add red1328 (.add red1325 (.add red1328 (.add red1328 red1332))))))))
def entry293 : Entry := ⟨(.bin .v 0 0 (.raw [1,1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 3)) red893) (.add (.mul (.arg (.prob .tail .here 2)) red879) (.add red1313 (.add red1313 red300))))) red40) red1340)),fun _ _ => by code_refl⟩
def red1351 : Term Key := (.div (.sub (.mul red273 (.mul .one (.atom Dict.k308))) (.mul .one (.atom Dict.k311))) red1277)
def red1354 : Term Key := (.div (.sub (.mul red285 (.mul .one (.atom Dict.k285))) (.mul .one (.atom Dict.k309))) red1277)
def red1362 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k311))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k311))) red1277) (.add red1284 (.add red1351 (.add red1287 (.add red1351 (.add red1287 (.add red1354 red1291))))))))
def red1365 : Term Key := (.mul .one (.sub (.sub (.mul .one red1256) red44) red1362))
def entry294 : Entry := ⟨(.bin .v 0 0 (.raw [1,1,2])),red1365,fun _ _ => by code_refl⟩
def red1375 : Term Key := (.div (.sub (.mul red273 (.mul .one (.atom Dict.k279))) (.mul .one (.atom Dict.k307))) red1277)
def red1379 : Term Key := (.add (.div (.sub (.mul red285 (.mul .one (.atom Dict.k268))) (.mul .one (.atom Dict.k285))) red1277) .zero)
def red1383 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k307))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k307))) red1277) (.add red1375 (.add red1375 red1379))))
def entry295 : Entry := ⟨(.bin .v 0 0 (.raw [1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 2)) red886) red289)) red48) red1383)),fun _ _ => by code_refl⟩
def red1398 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k308))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k308))) red1277) (.add red1328 (.add (.div (.sub (.mul red273 (.mul .one (.atom Dict.k285))) (.mul .one (.atom Dict.k308))) red1277) red1332))))
def red1401 : Term Key := (.mul .one (.sub (.sub (.mul .one (.add red1313 red300)) red52) red1398))
def entry296 : Entry := ⟨(.bin .v 0 0 (.raw [1,2])),red1401,fun _ _ => by code_refl⟩
def red1411 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k279))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k279))) red1277) (.add (.div (.sub (.mul red273 (.mul .one (.atom Dict.k268))) (.mul .one (.atom Dict.k279))) red1277) .zero)))
def entry297 : Entry := ⟨(.bin .v 0 0 (.raw [1])),(.mul .one (.sub red280 red1411)),fun _ _ => by code_refl⟩
def entry298 : Entry := ⟨(.bin .v 0 0 (.raw [2,1,1])),red1365,fun _ _ => by code_refl⟩
def entry299 : Entry := ⟨(.bin .v 0 0 (.raw [2,1])),red1401,fun _ _ => by code_refl⟩
def red1422 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k309))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k309))) red1277) (.add red1354 (.add red1354 red1291))))
def entry300 : Entry := ⟨(.bin .v 0 0 (.raw [2,2])),(.mul .one (.sub (.sub (.mul .one (.add red1251 red311)) red60) red1422)),fun _ _ => by code_refl⟩
def red1431 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k285))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k285))) red1277) red1379))
def entry301 : Entry := ⟨(.bin .v 0 0 (.raw [2])),(.mul .one (.sub (.sub (.mul .one red289) red64) red1431)),fun _ _ => by code_refl⟩
def red1439 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k268))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k268))) red1277) .zero))
def entry302 : Entry := ⟨(.bin .v 0 0 (.raw [])),(.mul .one (.sub red263 red1439)),fun _ _ => by code_refl⟩
def red1444 : Term Key := (.mul .one (.mul .one (.atom Dict.k324)))
def entry303 : Entry := ⟨(.bin .v 0 0 (.square .J .J)),(.mul .one (.sub (.sub red770 red81) red1444)),fun _ _ => by code_refl⟩
def red1450 : Term Key := (.mul .one (.mul .one (.atom Dict.k323)))
def red1453 : Term Key := (.mul .one (.sub (.sub red774 red85) red1450))
def entry304 : Entry := ⟨(.bin .v 0 0 (.square .J .U)),red1453,fun _ _ => by code_refl⟩
def entry305 : Entry := ⟨(.bin .v 0 0 (.square .U .J)),red1453,fun _ _ => by code_refl⟩
def red1456 : Term Key := (.mul .one (.mul .one (.atom Dict.k318)))
def entry306 : Entry := ⟨(.bin .v 0 0 (.square .U .U)),(.mul .one (.sub (.sub red778 red89) red1456)),fun _ _ => by code_refl⟩
def red1462 : Term Key := (.mul .one (.mul .one (.atom Dict.k349)))
def entry307 : Entry := ⟨(.bin .v 1 0 (.field .J [1,1])),(.mul .one (.sub (.sub red782 red93) red1462)),fun _ _ => by code_refl⟩
def red1468 : Term Key := (.mul .one (.mul .one (.atom Dict.k347)))
def entry308 : Entry := ⟨(.bin .v 1 0 (.field .J [1])),(.mul .one (.sub (.sub red786 red97) red1468)),fun _ _ => by code_refl⟩
def red1474 : Term Key := (.mul .one (.mul .one (.atom Dict.k348)))
def entry309 : Entry := ⟨(.bin .v 1 0 (.field .J [2])),(.mul .one (.sub (.sub red790 red101) red1474)),fun _ _ => by code_refl⟩
def red1480 : Term Key := (.mul .one (.mul .one (.atom Dict.k346)))
def entry310 : Entry := ⟨(.bin .v 1 0 (.field .J [])),(.mul .one (.sub (.sub red794 red105) red1480)),fun _ _ => by code_refl⟩
def red1486 : Term Key := (.mul .one (.mul .one (.atom Dict.k344)))
def entry311 : Entry := ⟨(.bin .v 1 0 (.field .U [1,1])),(.mul .one (.sub (.sub red798 red109) red1486)),fun _ _ => by code_refl⟩
def red1492 : Term Key := (.mul .one (.mul .one (.atom Dict.k342)))
def entry312 : Entry := ⟨(.bin .v 1 0 (.field .U [1])),(.mul .one (.sub (.sub red802 red113) red1492)),fun _ _ => by code_refl⟩
def red1498 : Term Key := (.mul .one (.mul .one (.atom Dict.k343)))
def entry313 : Entry := ⟨(.bin .v 1 0 (.field .U [2])),(.mul .one (.sub (.sub red806 red117) red1498)),fun _ _ => by code_refl⟩
def red1504 : Term Key := (.mul .one (.mul .one (.atom Dict.k341)))
def entry314 : Entry := ⟨(.bin .v 1 0 (.field .U [])),(.mul .one (.sub (.sub red810 red121) red1504)),fun _ _ => by code_refl⟩
def red1513 : Term Key := (.add (.mul red1041 red320) .zero)
def red1514 : Term Key := (.add (.mul red1039 red329) red1513)
def red1516 : Term Key := (.add (.mul red341 red944) (.add (.mul red1039 red329) red1514))
def red1520 : Term Key := (.add (.mul red331 red936) (.add (.mul red341 red944) (.add (.mul red341 red944) (.add (.mul red1039 red329) red1516))))
def red1533 : Term Key := (.mul red331 (.mul .one (.atom Dict.k310)))
def red1534 : Term Key := (.mul red341 (.mul .one (.atom Dict.k307)))
def red1535 : Term Key := (.mul red1039 (.mul .one (.atom Dict.k279)))
def red1537 : Term Key := (.add (.mul red1041 (.mul .one (.atom Dict.k268))) .zero)
def red1540 : Term Key := (.add red1534 (.add red1535 (.add red1535 red1537)))
def red1544 : Term Key := (.add red1533 (.add red1534 (.add red1534 (.add red1535 red1540))))
def red1554 : Term Key := (.sub .one (.div .one (.arg (.name .r))))
def red1559 : Term Key := (.sub red1276 (.arg (.rank .two)))
def red1564 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k332))) (.mul .one (.atom Dict.k339))) (.mul .one (.atom Dict.k340))) red1559)
def red1568 : Term Key := (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k325))) (.mul .one (.atom Dict.k334))) (.mul .one (.atom Dict.k337))) red1559)
def red1572 : Term Key := (.div (.add (.sub (.mul red296 (.mul .one (.atom Dict.k282))) (.mul .one (.atom Dict.k335))) (.mul .one (.atom Dict.k336))) red1559)
def red1577 : Term Key := (.add (.div (.add (.sub (.mul red307 red484) (.mul .one (.atom Dict.k300))) (.mul .one (.atom Dict.k301))) red1559) .zero)
def red1592 : Term Key := (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k339))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k339))) (.mul .one (.atom Dict.k339))) red1559) (.add red1564 (.add red1564 (.add red1568 (.add red1564 (.add red1568 (.add red1568 (.add red1572 (.add red1564 (.add red1568 (.add red1568 (.add red1572 (.add red1568 (.add red1572 (.add red1572 red1577)))))))))))))))
def red1595 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k313))) (.add red1533 (.add red1533 (.add red1534 (.add red1533 (.add red1534 (.add red1534 (.add red1535 red1544))))))))) (.mul red1554 red1592)))
def entry315 : Entry := ⟨(.bin .v 1 0 (.raw [1,1,1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul red321 red924) (.add (.mul red331 red936) (.add (.mul red331 red936) (.add (.mul red341 red944) (.add (.mul red331 red936) (.add (.mul red341 red944) (.add (.mul red341 red944) (.add (.mul red1039 red329) red1520))))))))) red131) red1595)),fun _ _ => by code_refl⟩
def red1603 : Term Key := (.add (.mul red1039 red320) .zero)
def red1604 : Term Key := (.add (.mul red341 red329) red1603)
def red1606 : Term Key := (.add (.mul red331 red944) (.add (.mul red341 red329) red1604))
def red1614 : Term Key := (.mul red331 (.mul .one (.atom Dict.k307)))
def red1615 : Term Key := (.mul red341 (.mul .one (.atom Dict.k279)))
def red1617 : Term Key := (.add (.mul red1039 (.mul .one (.atom Dict.k268))) .zero)
def red1620 : Term Key := (.add red1614 (.add red1615 (.add red1615 red1617)))
def red1633 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k325))) (.mul .one (.atom Dict.k332))) (.mul .one (.atom Dict.k333))) red1559)
def red1637 : Term Key := (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k282))) (.mul .one (.atom Dict.k327))) (.mul .one (.atom Dict.k328))) red1559)
def red1642 : Term Key := (.add (.div (.add (.sub (.mul red296 red484) (.mul .one (.atom Dict.k294))) (.mul .one (.atom Dict.k295))) red1559) .zero)
def red1651 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k310))) (.add red1614 (.add red1614 (.add red1615 red1620))))) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k332))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k332))) (.mul .one (.atom Dict.k332))) red1559) (.add red1633 (.add red1633 (.add red1637 (.add red1633 (.add red1637 (.add red1637 red1642)))))))))
def entry316 : Entry := ⟨(.bin .v 1 0 (.raw [1,1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul red321 red936) (.add (.mul red331 red944) (.add (.mul red331 red944) (.add (.mul red341 red329) red1606))))) red135) (.mul .one red1651))),fun _ _ => by code_refl⟩
def red1659 : Term Key := (.add (.mul red341 red339) red1513)
def red1661 : Term Key := (.add (.mul red331 red933) (.add (.mul red1039 red329) red1659))
def red1669 : Term Key := (.mul red331 (.mul .one (.atom Dict.k308)))
def red1670 : Term Key := (.mul red341 (.mul .one (.atom Dict.k285)))
def red1673 : Term Key := (.add red1669 (.add red1535 (.add red1670 red1537)))
def red1686 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k327))) (.mul .one (.atom Dict.k334))) (.mul .one (.atom Dict.k338))) red1559)
def red1690 : Term Key := (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k288))) (.mul .one (.atom Dict.k330))) (.mul .one (.atom Dict.k331))) red1559)
def red1699 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k311))) (.add red1534 (.add red1669 (.add red1535 red1673))))) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k334))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k334))) (.mul .one (.atom Dict.k334))) red1559) (.add red1568 (.add red1686 (.add red1572 (.add red1686 (.add red1572 (.add red1690 red1577)))))))))
def red1703 : Term Key := (.mul .one (.sub (.sub (.mul .one (.add (.mul red321 red914) (.add (.mul red341 red944) (.add (.mul red331 red933) (.add (.mul red1039 red329) red1661))))) red139) (.mul .one red1699)))
def entry317 : Entry := ⟨(.bin .v 1 0 (.raw [1,1,2])),red1703,fun _ _ => by code_refl⟩
def red1706 : Term Key := (.add (.mul red331 red329) red343)
def red1712 : Term Key := (.mul red331 (.mul .one (.atom Dict.k279)))
def red1714 : Term Key := (.add (.mul red341 (.mul .one (.atom Dict.k268))) .zero)
def red1726 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k282))) (.mul .one (.atom Dict.k325))) (.mul .one (.atom Dict.k326))) red1559)
def red1731 : Term Key := (.add (.div (.add (.sub (.mul red285 red484) (.mul .one (.atom Dict.k288))) (.mul .one (.atom Dict.k289))) red1559) .zero)
def red1737 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k307))) (.add red1712 (.add red1712 red1714)))) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k325))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k325))) (.mul .one (.atom Dict.k325))) red1559) (.add red1726 (.add red1726 red1731))))))
def entry318 : Entry := ⟨(.bin .v 1 0 (.raw [1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul red321 red944) (.add (.mul red331 red329) red1706))) red143) red1737)),fun _ _ => by code_refl⟩
def red1743 : Term Key := (.add (.mul red331 red339) red1603)
def red1750 : Term Key := (.add (.mul red331 (.mul .one (.atom Dict.k285))) red1617)

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup02

/- Erdos1020General/CodeLookup03.lean -/
section FileCodeLookup03
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red1766 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k308))) (.add red1615 red1750))) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k327))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k327))) (.mul .one (.atom Dict.k327))) red1559) (.add red1637 (.add (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k288))) (.mul .one (.atom Dict.k327))) (.mul .one (.atom Dict.k329))) red1559) red1642)))))
def red1770 : Term Key := (.mul .one (.sub (.sub (.mul .one (.add (.mul red321 red933) (.add (.mul red341 red329) red1743))) red147) (.mul .one red1766)))
def entry319 : Entry := ⟨(.bin .v 1 0 (.raw [1,2])),red1770,fun _ _ => by code_refl⟩
def red1774 : Term Key := (.add (.mul red331 (.mul .one (.atom Dict.k268))) .zero)
def red1788 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k279))) red1774)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k282))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k282))) (.mul .one (.atom Dict.k282))) red1559) (.add (.div (.add (.sub (.mul red273 red484) (.mul .one (.atom Dict.k282))) (.mul .one (.atom Dict.k283))) red1559) .zero))))
def entry320 : Entry := ⟨(.bin .v 1 0 (.raw [1])),(.mul .one (.sub red336 (.mul .one red1788))),fun _ _ => by code_refl⟩
def entry321 : Entry := ⟨(.bin .v 1 0 (.raw [2,1,1])),red1703,fun _ _ => by code_refl⟩
def entry322 : Entry := ⟨(.bin .v 1 0 (.raw [2,1])),red1770,fun _ _ => by code_refl⟩
def red1809 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k309))) (.add red1670 (.add red1670 red1537)))) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k330))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k330))) (.mul .one (.atom Dict.k330))) red1559) (.add red1690 (.add red1690 red1577))))))
def entry323 : Entry := ⟨(.bin .v 1 0 (.raw [2,2])),(.mul .one (.sub (.sub (.mul .one (.add (.mul red321 (.add red907 red910)) (.add (.mul red341 red339) red1659))) red155) red1809)),fun _ _ => by code_refl⟩
def red1824 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k285))) red1714)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k288))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k288))) (.mul .one (.atom Dict.k288))) red1559) red1731))))
def entry324 : Entry := ⟨(.bin .v 1 0 (.raw [2])),(.mul .one (.sub red346 red1824)),fun _ _ => by code_refl⟩
def red1838 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k268))) .zero)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 red484) (.mul (.mul (.arg (.rank .prev)) .one) (.sub .one (.atom Dict.k270)))) red484) red1559) .zero))))
def entry325 : Entry := ⟨(.bin .v 1 0 (.raw [])),(.mul .one (.sub red325 red1838)),fun _ _ => by code_refl⟩
def red1843 : Term Key := (.mul .one (.mul .one (.atom Dict.k351)))
def entry326 : Entry := ⟨(.bin .v 1 0 (.square .J .J)),(.mul .one (.sub (.sub red814 red172) red1843)),fun _ _ => by code_refl⟩
def red1849 : Term Key := (.mul .one (.mul .one (.atom Dict.k350)))
def red1852 : Term Key := (.mul .one (.sub (.sub red818 red176) red1849))
def entry327 : Entry := ⟨(.bin .v 1 0 (.square .J .U)),red1852,fun _ _ => by code_refl⟩
def entry328 : Entry := ⟨(.bin .v 1 0 (.square .U .J)),red1852,fun _ _ => by code_refl⟩
def red1855 : Term Key := (.mul .one (.mul .one (.atom Dict.k345)))
def entry329 : Entry := ⟨(.bin .v 1 0 (.square .U .U)),(.mul .one (.sub (.sub red822 red180) red1855)),fun _ _ => by code_refl⟩
def red1861 : Term Key := (.mul .one (.mul .one (.atom Dict.k358)))
def entry330 : Entry := ⟨(.bin .v 1 1 (.field .J [1])),(.mul .one (.sub (.sub red826 red184) red1861)),fun _ _ => by code_refl⟩
def red1867 : Term Key := (.mul .one (.mul .one (.atom Dict.k353)))
def entry331 : Entry := ⟨(.bin .v 1 1 (.field .J [])),(.mul .one (.sub (.sub red830 red188) red1867)),fun _ _ => by code_refl⟩
def red1873 : Term Key := (.mul .one (.mul .one (.atom Dict.k357)))
def entry332 : Entry := ⟨(.bin .v 1 1 (.field .U [1])),(.mul .one (.sub (.sub red834 red192) red1873)),fun _ _ => by code_refl⟩
def red1879 : Term Key := (.mul .one (.mul .one (.atom Dict.k352)))
def entry333 : Entry := ⟨(.bin .v 1 1 (.field .U [])),(.mul .one (.sub (.sub red838 red196) red1879)),fun _ _ => by code_refl⟩
def red1893 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k333))) (.mul .one (.atom Dict.k340))) (.mul .one (.atom Dict.k337))) red1559)
def red1897 : Term Key := (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k326))) (.mul .one (.atom Dict.k338))) (.mul .one (.atom Dict.k336))) red1559)
def red1902 : Term Key := (.add (.div (.add (.sub (.mul red296 (.mul .one (.atom Dict.k283))) (.mul .one (.atom Dict.k356))) (.mul .one (.atom Dict.k301))) red1559) .zero)
def red1912 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1544) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k340))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k340))) (.mul .one (.atom Dict.k340))) red1559) (.add red1893 (.add red1893 (.add red1897 (.add red1893 (.add red1897 (.add red1897 red1902))))))))))
def entry334 : Entry := ⟨(.bin .v 1 1 (.raw [1,1,1])),(.mul .one (.sub (.sub (.mul .one red1520) red200) red1912)),fun _ _ => by code_refl⟩
def red1926 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k326))) (.mul .one (.atom Dict.k333))) (.mul .one (.atom Dict.k328))) red1559)
def red1931 : Term Key := (.add (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k283))) (.mul .one (.atom Dict.k329))) (.mul .one (.atom Dict.k295))) red1559) .zero)
def red1937 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1620) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k333))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k333))) (.mul .one (.atom Dict.k333))) red1559) (.add red1926 (.add red1926 red1931))))))
def entry335 : Entry := ⟨(.bin .v 1 1 (.raw [1,1])),(.mul .one (.sub (.sub (.mul .one red1606) red204) red1937)),fun _ _ => by code_refl⟩
def red1956 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) red1673) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k338))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k338))) (.mul .one (.atom Dict.k338))) red1559) (.add red1897 (.add (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k329))) (.mul .one (.atom Dict.k338))) (.mul .one (.atom Dict.k331))) red1559) red1902)))))
def red1960 : Term Key := (.mul .one (.sub (.sub (.mul .one red1661) red208) (.mul .one red1956)))
def entry336 : Entry := ⟨(.bin .v 1 1 (.raw [1,2])),red1960,fun _ _ => by code_refl⟩
def red1975 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add red1712 red1714)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k326))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k326))) (.mul .one (.atom Dict.k326))) red1559) (.add (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k283))) (.mul .one (.atom Dict.k326))) (.mul .one (.atom Dict.k289))) red1559) .zero))))
def entry337 : Entry := ⟨(.bin .v 1 1 (.raw [1])),(.mul .one (.sub (.sub (.mul .one red1706) red212) (.mul .one red1975))),fun _ _ => by code_refl⟩
def entry338 : Entry := ⟨(.bin .v 1 1 (.raw [2,1])),red1960,fun _ _ => by code_refl⟩
def red1990 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1750) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k329))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k329))) (.mul .one (.atom Dict.k329))) red1559) red1931))))
def entry339 : Entry := ⟨(.bin .v 1 1 (.raw [2])),(.mul .one (.sub (.sub (.mul .one red1743) red216) red1990)),fun _ _ => by code_refl⟩
def red2003 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1774) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k283))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k283))) (.mul .one (.atom Dict.k283))) red1559) .zero))))
def entry340 : Entry := ⟨(.bin .v 1 1 (.raw [])),(.mul .one (.sub (.sub (.mul .one red333) red220) red2003)),fun _ _ => by code_refl⟩
def red2008 : Term Key := (.mul .one (.mul .one (.atom Dict.k355)))
def entry341 : Entry := ⟨(.bin .v 1 2 (.field .J [])),(.mul .one (.sub (.sub red842 red224) red2008)),fun _ _ => by code_refl⟩
def red2014 : Term Key := (.mul .one (.mul .one (.atom Dict.k354)))
def entry342 : Entry := ⟨(.bin .v 1 2 (.field .U [])),(.mul .one (.sub (.sub red846 red228) red2014)),fun _ _ => by code_refl⟩
def red2028 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k328))) (.mul .one (.atom Dict.k337))) (.mul .one (.atom Dict.k336))) red1559)
def red2033 : Term Key := (.add (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k289))) (.mul .one (.atom Dict.k331))) (.mul .one (.atom Dict.k301))) red1559) .zero)
def red2039 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1540) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k337))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k337))) (.mul .one (.atom Dict.k337))) red1559) (.add red2028 (.add red2028 red2033))))))
def entry343 : Entry := ⟨(.bin .v 1 2 (.raw [1,1])),(.mul .one (.sub (.sub (.mul .one red1516) red232) red2039)),fun _ _ => by code_refl⟩
def red2057 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add red1615 red1617)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k328))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k328))) (.mul .one (.atom Dict.k328))) red1559) (.add (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k289))) (.mul .one (.atom Dict.k328))) (.mul .one (.atom Dict.k295))) red1559) .zero))))
def entry344 : Entry := ⟨(.bin .v 1 2 (.raw [1])),(.mul .one (.sub (.sub (.mul .one red1604) red236) (.mul .one red2057))),fun _ _ => by code_refl⟩
def red2072 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add red1670 red1537)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k331))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k331))) (.mul .one (.atom Dict.k331))) red1559) red2033))))
def entry345 : Entry := ⟨(.bin .v 1 2 (.raw [2])),(.mul .one (.sub (.sub (.mul .one red1659) red240) red2072)),fun _ _ => by code_refl⟩
def red2085 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1714) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k289))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k289))) (.mul .one (.atom Dict.k289))) red1559) .zero))))
def entry346 : Entry := ⟨(.bin .v 1 2 (.raw [])),(.mul .one (.sub (.sub (.mul .one red343) red244) red2085)),fun _ _ => by code_refl⟩
def red2102 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add red1535 red1537)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k336))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k336))) (.mul .one (.atom Dict.k336))) red1559) (.add (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k295))) (.mul .one (.atom Dict.k336))) (.mul .one (.atom Dict.k301))) red1559) .zero))))
def entry347 : Entry := ⟨(.bin .v 1 3 (.raw [1])),(.mul .one (.sub (.sub (.mul .one red1514) red248) (.mul .one red2102))),fun _ _ => by code_refl⟩
def red2117 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1617) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k295))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k295))) (.mul .one (.atom Dict.k295))) red1559) .zero))))
def entry348 : Entry := ⟨(.bin .v 1 3 (.raw [])),(.mul .one (.sub (.sub (.mul .one red1603) red252) red2117)),fun _ _ => by code_refl⟩
def red2131 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1537) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k301))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k301))) (.mul .one (.atom Dict.k301))) red1559) .zero))))
def entry349 : Entry := ⟨(.bin .v 1 4 (.raw [])),(.mul .one (.sub (.sub (.mul .one red1513) red256) red2131)),fun _ _ => by code_refl⟩
def entry350 : Entry := ⟨Dict.k322,(.mul .one red1197),fun _ _ => by code_refl⟩
def entry351 : Entry := ⟨Dict.k320,(.mul .one red1203),fun _ _ => by code_refl⟩
def entry352 : Entry := ⟨Dict.k321,(.mul .one red1209),fun _ _ => by code_refl⟩
def entry353 : Entry := ⟨Dict.k319,(.mul .one red1215),fun _ _ => by code_refl⟩
def entry354 : Entry := ⟨Dict.k317,(.mul .one red1221),fun _ _ => by code_refl⟩
def entry355 : Entry := ⟨Dict.k315,(.mul .one red1227),fun _ _ => by code_refl⟩
def entry356 : Entry := ⟨Dict.k316,(.mul .one red1233),fun _ _ => by code_refl⟩
def entry357 : Entry := ⟨Dict.k314,(.mul .one red1239),fun _ _ => by code_refl⟩
def entry358 : Entry := ⟨(.bin .w 0 0 (.raw [1,1,1,1])),(.mul .one red1307),fun _ _ => by code_refl⟩
def entry359 : Entry := ⟨(.bin .w 0 0 (.raw [1,1,1])),(.mul .one red1340),fun _ _ => by code_refl⟩
def entry360 : Entry := ⟨(.bin .w 0 0 (.raw [1,1,2])),(.mul .one red1362),fun _ _ => by code_refl⟩
def entry361 : Entry := ⟨(.bin .w 0 0 (.raw [1,1])),(.mul .one red1383),fun _ _ => by code_refl⟩
def entry362 : Entry := ⟨(.bin .w 0 0 (.raw [1,2])),(.mul .one red1398),fun _ _ => by code_refl⟩
def entry363 : Entry := ⟨(.bin .w 0 0 (.raw [1])),(.mul .one red1411),fun _ _ => by code_refl⟩
def entry364 : Entry := ⟨(.bin .w 0 0 (.raw [2,1,1])),(.mul .one red1362),fun _ _ => by code_refl⟩
def entry365 : Entry := ⟨(.bin .w 0 0 (.raw [2,1])),(.mul .one red1398),fun _ _ => by code_refl⟩
def entry366 : Entry := ⟨(.bin .w 0 0 (.raw [2,2])),(.mul .one red1422),fun _ _ => by code_refl⟩
def entry367 : Entry := ⟨(.bin .w 0 0 (.raw [2])),(.mul .one red1431),fun _ _ => by code_refl⟩
def entry368 : Entry := ⟨(.bin .w 0 0 (.raw [])),(.mul .one red1439),fun _ _ => by code_refl⟩
def entry369 : Entry := ⟨Dict.k324,(.mul .one red1444),fun _ _ => by code_refl⟩
def entry370 : Entry := ⟨Dict.k323,(.mul .one red1450),fun _ _ => by code_refl⟩
def entry371 : Entry := ⟨(.bin .w 0 0 (.square .U .J)),(.mul .one red1450),fun _ _ => by code_refl⟩
def entry372 : Entry := ⟨Dict.k318,(.mul .one red1456),fun _ _ => by code_refl⟩
def entry373 : Entry := ⟨Dict.k349,(.mul .one red1462),fun _ _ => by code_refl⟩
def entry374 : Entry := ⟨Dict.k347,(.mul .one red1468),fun _ _ => by code_refl⟩
def entry375 : Entry := ⟨Dict.k348,(.mul .one red1474),fun _ _ => by code_refl⟩
def entry376 : Entry := ⟨Dict.k346,(.mul .one red1480),fun _ _ => by code_refl⟩
def entry377 : Entry := ⟨Dict.k344,(.mul .one red1486),fun _ _ => by code_refl⟩
def entry378 : Entry := ⟨Dict.k342,(.mul .one red1492),fun _ _ => by code_refl⟩
def entry379 : Entry := ⟨Dict.k343,(.mul .one red1498),fun _ _ => by code_refl⟩
def entry380 : Entry := ⟨Dict.k341,(.mul .one red1504),fun _ _ => by code_refl⟩
def entry381 : Entry := ⟨(.bin .w 1 0 (.raw [1,1,1,1])),(.mul .one red1595),fun _ _ => by code_refl⟩
def entry382 : Entry := ⟨(.bin .w 1 0 (.raw [1,1,1])),(.mul .one (.mul .one red1651)),fun _ _ => by code_refl⟩
def entry383 : Entry := ⟨(.bin .w 1 0 (.raw [1,1,2])),(.mul .one (.mul .one red1699)),fun _ _ => by code_refl⟩
def entry384 : Entry := ⟨(.bin .w 1 0 (.raw [1,1])),(.mul .one red1737),fun _ _ => by code_refl⟩
def entry385 : Entry := ⟨(.bin .w 1 0 (.raw [1,2])),(.mul .one (.mul .one red1766)),fun _ _ => by code_refl⟩
def entry386 : Entry := ⟨(.bin .w 1 0 (.raw [1])),(.mul .one (.mul .one red1788)),fun _ _ => by code_refl⟩
def entry387 : Entry := ⟨(.bin .w 1 0 (.raw [2,1,1])),(.mul .one (.mul .one red1699)),fun _ _ => by code_refl⟩
def entry388 : Entry := ⟨(.bin .w 1 0 (.raw [2,1])),(.mul .one (.mul .one red1766)),fun _ _ => by code_refl⟩
def entry389 : Entry := ⟨(.bin .w 1 0 (.raw [2,2])),(.mul .one red1809),fun _ _ => by code_refl⟩
def entry390 : Entry := ⟨(.bin .w 1 0 (.raw [2])),(.mul .one red1824),fun _ _ => by code_refl⟩
def entry391 : Entry := ⟨(.bin .w 1 0 (.raw [])),(.mul .one red1838),fun _ _ => by code_refl⟩
def entry392 : Entry := ⟨Dict.k351,(.mul .one red1843),fun _ _ => by code_refl⟩
def entry393 : Entry := ⟨Dict.k350,(.mul .one red1849),fun _ _ => by code_refl⟩
def entry394 : Entry := ⟨(.bin .w 1 0 (.square .U .J)),(.mul .one red1849),fun _ _ => by code_refl⟩
def entry395 : Entry := ⟨Dict.k345,(.mul .one red1855),fun _ _ => by code_refl⟩
def entry396 : Entry := ⟨Dict.k358,(.mul .one red1861),fun _ _ => by code_refl⟩
def entry397 : Entry := ⟨Dict.k353,(.mul .one red1867),fun _ _ => by code_refl⟩
def entry398 : Entry := ⟨Dict.k357,(.mul .one red1873),fun _ _ => by code_refl⟩
def entry399 : Entry := ⟨Dict.k352,(.mul .one red1879),fun _ _ => by code_refl⟩
def entry400 : Entry := ⟨(.bin .w 1 1 (.raw [1,1,1])),(.mul .one red1912),fun _ _ => by code_refl⟩
def entry401 : Entry := ⟨(.bin .w 1 1 (.raw [1,1])),(.mul .one red1937),fun _ _ => by code_refl⟩
def entry402 : Entry := ⟨(.bin .w 1 1 (.raw [1,2])),(.mul .one (.mul .one red1956)),fun _ _ => by code_refl⟩
def entry403 : Entry := ⟨(.bin .w 1 1 (.raw [1])),(.mul .one (.mul .one red1975)),fun _ _ => by code_refl⟩
def entry404 : Entry := ⟨(.bin .w 1 1 (.raw [2,1])),(.mul .one (.mul .one red1956)),fun _ _ => by code_refl⟩
def entry405 : Entry := ⟨(.bin .w 1 1 (.raw [2])),(.mul .one red1990),fun _ _ => by code_refl⟩
def entry406 : Entry := ⟨(.bin .w 1 1 (.raw [])),(.mul .one red2003),fun _ _ => by code_refl⟩
def entry407 : Entry := ⟨Dict.k355,(.mul .one red2008),fun _ _ => by code_refl⟩
def entry408 : Entry := ⟨Dict.k354,(.mul .one red2014),fun _ _ => by code_refl⟩
def entry409 : Entry := ⟨(.bin .w 1 2 (.raw [1,1])),(.mul .one red2039),fun _ _ => by code_refl⟩
def entry410 : Entry := ⟨(.bin .w 1 2 (.raw [1])),(.mul .one (.mul .one red2057)),fun _ _ => by code_refl⟩
def entry411 : Entry := ⟨(.bin .w 1 2 (.raw [2])),(.mul .one red2072),fun _ _ => by code_refl⟩
def entry412 : Entry := ⟨(.bin .w 1 2 (.raw [])),(.mul .one red2085),fun _ _ => by code_refl⟩
def entry413 : Entry := ⟨(.bin .w 1 3 (.raw [1])),(.mul .one (.mul .one red2102)),fun _ _ => by code_refl⟩
def entry414 : Entry := ⟨(.bin .w 1 3 (.raw [])),(.mul .one red2117),fun _ _ => by code_refl⟩
def entry415 : Entry := ⟨(.bin .w 1 4 (.raw [])),(.mul .one red2131),fun _ _ => by code_refl⟩
def entry416 : Entry := ⟨Dict.k0,(.atom Dict.k0),fun _ _ => by code_refl⟩
def red2200 : Term Key := (.sub (.mul (.div .zero red272) .one) .zero)
def red2197 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) .one) .zero)
def red2203 : Term Key := (.sub (.mul (.div .zero red272) red2200) (.add red2197 .zero))
def red2208 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2197) .zero)
def red2209 : Term Key := (.add (.mul (.arg (.prob .all .here 2)) red2203) red2208)
def red2212 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2200) .zero)
def entry417 : Entry := ⟨(.first 0 0),(.sub (.mul .one red2209) (.mul (.mul .one red2212) (.mul .one red2212))),fun _ _ => by code_refl⟩
def red2218 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) .one) .zero)
def red2221 : Term Key := (.sub (.mul (.div .zero red272) red2197) (.add red2218 .zero))
def red2222 : Term Key := (.mul (.arg (.prob .all .here 2)) red2221)
def red2224 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2218) .zero)
def red2226 : Term Key := (.mul .one (.add red2222 red2224))
def entry418 : Entry := ⟨(.first 1 0),(.sub red2226 (.mul (.mul .one red2208) (.mul .one red2212))),fun _ _ => by code_refl⟩
def red2232 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) .one) .zero)
def red2235 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2197) (.add red2232 .zero))
def red2236 : Term Key := (.mul (.arg (.prob .all .here 2)) red2235)
def red2238 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2232) .zero)
def red2240 : Term Key := (.mul .one (.add red2236 red2238))
def entry419 : Entry := ⟨(.first 1 1),(.sub red2240 (.mul (.mul .one red2208) (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2250 : Term Key := (.div (.mul red272 (.arg (.name .N))) red272)
def red2248 : Term Key := (.mul .one (.mul .one (.atom Dict.k23)))
def red2254 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2248) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k23)))) (.arg (.name .m))))
def red2245 : Term Key := (.mul .one (.mul .one (.atom Dict.k20)))
def red2262 : Term Key := (.sub (.add red2254 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) red2245) red2248) (.arg (.name .m)))) .zero)) (.mul red2245 (.mul .one red2212)))
def entry420 : Entry := ⟨(.first 10 0),red2262,fun _ _ => by code_refl⟩
def red2265 : Term Key := (.mul .one (.mul .one (.atom Dict.k34)))
def entry421 : Entry := ⟨(.first 10 1),(.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2265) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k34)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) red2245) red2265) (.arg (.name .m)))) .zero)) (.mul red2245 (.mul .one red2208))),fun _ _ => by code_refl⟩
def entry422 : Entry := ⟨Dict.k72,(.atom Dict.k72),fun _ _ => by code_refl⟩
def red2282 : Term Key := (.mul .one (.mul .one (.atom Dict.k36)))
def entry423 : Entry := ⟨(.first 10 2),(.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2282) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k36)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) red2245) red2282) (.arg (.name .m)))) .zero)) (.mul red2245 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry424 : Entry := ⟨(.first 10 3),(.mul (.arg (.name .b)) red2262),fun _ _ => by code_refl⟩
def entry425 : Entry := ⟨Dict.k66,(.atom Dict.k66),fun _ _ => by code_refl⟩
def entry426 : Entry := ⟨Dict.k67,(.atom Dict.k67),fun _ _ => by code_refl⟩
def entry427 : Entry := ⟨Dict.k68,(.atom Dict.k68),fun _ _ => by code_refl⟩
def entry428 : Entry := ⟨Dict.k69,(.atom Dict.k69),fun _ _ => by code_refl⟩
def entry429 : Entry := ⟨Dict.k70,(.atom Dict.k70),fun _ _ => by code_refl⟩
def entry430 : Entry := ⟨Dict.k71,(.atom Dict.k71),fun _ _ => by code_refl⟩
def red2307 : Term Key := (.mul .one (.mul .one (.atom Dict.k41)))
def red2328 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k22))) (.mul .one (.atom Dict.k25))) (.arg (.name .m))))
def red2332 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k23))) (.arg (.name .m))))
def red2310 : Term Key := (.mul (.sub .one (.arg (.name .b))) (.sub .one (.atom Dict.k0)))
def red2337 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k21))) (.arg (.name .m)))) .zero)
def red2344 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k25))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k25))) (.arg (.name .m)))) (.add red2328 (.add red2328 (.add red2332 (.add red2328 (.add red2332 (.add red2332 red2337)))))))
def red2353 : Term Key := (.mul .one (.mul .one (.atom Dict.k29)))
def red2362 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k22))) (.arg (.name .m))))
def red2367 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k20))) (.arg (.name .m)))) .zero)
def red2370 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k22))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k22))) (.arg (.name .m)))) (.add red2362 (.add red2362 red2367)))
def red2374 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2353) (.mul (.arg (.name .B)) (.mul .one red2370)))
def red2376 : Term Key := (.sub (.add (.mul (.sub .one (.arg (.name .B))) red2307) (.mul (.arg (.name .B)) (.mul .one red2344))) (.mul red2374 (.mul .one red2212)))
def entry431 : Entry := ⟨(.first 11 0),red2376,fun _ _ => by code_refl⟩
def red2379 : Term Key := (.mul .one (.mul .one (.atom Dict.k42)))
def red2390 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k26))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k26))) (.arg (.name .m))))
def red2394 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k22))) (.mul .one (.atom Dict.k26))) (.arg (.name .m))))
def red2398 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k23))) (.mul .one (.atom Dict.k26))) (.arg (.name .m))))
def red2402 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k24))) (.arg (.name .m))))
def red2406 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k20))) (.mul .one (.atom Dict.k34))) (.arg (.name .m))))
def red2411 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k32))) (.arg (.name .m)))) .zero)
def red2418 : Term Key := (.add red2390 (.add red2394 (.add red2398 (.add red2402 (.add red2398 (.add red2402 (.add red2406 red2411)))))))
def entry432 : Entry := ⟨(.first 11 1),(.sub (.add (.mul (.sub .one (.arg (.name .B))) red2379) (.mul (.arg (.name .B)) (.mul .one red2418))) (.mul red2374 (.mul .one red2208))),fun _ _ => by code_refl⟩
def entry433 : Entry := ⟨Dict.k79,(.atom Dict.k79),fun _ _ => by code_refl⟩
def entry434 : Entry := ⟨Dict.k80,(.atom Dict.k80),fun _ _ => by code_refl⟩
def red2429 : Term Key := (.mul .one (.mul .one (.atom Dict.k43)))
def red2445 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k22))) (.mul .one (.atom Dict.k27))) (.arg (.name .m))))
def red2449 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k24))) (.mul .one (.atom Dict.k27))) (.arg (.name .m))))
def red2453 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k44))) (.arg (.name .m))))
def red2463 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k18) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k37))) (.arg (.name .m)))) .zero)
def red2464 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k21))) (.mul .one (.atom Dict.k36))) (.arg (.name .m)))) red2463)
def red2471 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k27))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k27))) (.arg (.name .m)))) (.add red2445 (.add red2449 (.add red2453 (.add red2449 (.add red2453 red2464)))))))
def entry435 : Entry := ⟨(.first 11 2),(.sub (.add (.mul (.sub .one (.arg (.name .B))) red2429) (.mul (.arg (.name .B)) red2471)) (.mul red2374 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry436 : Entry := ⟨(.first 11 3),(.mul (.arg (.name .b)) red2376),fun _ _ => by code_refl⟩
def entry437 : Entry := ⟨Dict.k73,(.atom Dict.k73),fun _ _ => by code_refl⟩
def entry438 : Entry := ⟨Dict.k74,(.atom Dict.k74),fun _ _ => by code_refl⟩
def entry439 : Entry := ⟨Dict.k75,(.atom Dict.k75),fun _ _ => by code_refl⟩
def entry440 : Entry := ⟨Dict.k76,(.atom Dict.k76),fun _ _ => by code_refl⟩
def entry441 : Entry := ⟨Dict.k77,(.atom Dict.k77),fun _ _ => by code_refl⟩
def entry442 : Entry := ⟨Dict.k78,(.atom Dict.k78),fun _ _ => by code_refl⟩
def red2485 : Term Key := (.sub (.mul (.div .zero red272) red2218) (.add red2232 .zero))
def red2486 : Term Key := (.mul (.arg (.prob .all .here 2)) red2485)
def red2488 : Term Key := (.mul .one (.add red2486 red2238))
def entry443 : Entry := ⟨(.first 2 0),(.sub red2488 (.mul (.mul .one red2224) (.mul .one red2212))),fun _ _ => by code_refl⟩
def red2492 : Term Key := (.sub (.mul (.div (.atom Dict.k18) red272) .one) .zero)
def red2495 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2218) (.add red2492 .zero))
def red2496 : Term Key := (.mul (.arg (.prob .all .here 2)) red2495)
def red2498 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2492) .zero)
def red2500 : Term Key := (.mul .one (.add red2496 red2498))
def entry444 : Entry := ⟨(.first 2 1),(.sub red2500 (.mul (.mul .one red2224) (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2506 : Term Key := (.sub (.mul (.div (.atom Dict.k19) red272) .one) .zero)
def red2509 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2218) (.add red2506 .zero))
def red2510 : Term Key := (.mul (.arg (.prob .all .here 2)) red2509)

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup03

/- Erdos1020General/CodeLookup04.lean -/
section FileCodeLookup04
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red2512 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2506) .zero)
def red2514 : Term Key := (.mul .one (.add red2510 red2512))
def entry445 : Entry := ⟨(.first 2 2),(.sub red2514 (.mul (.mul .one red2224) (.mul .one red2224))),fun _ _ => by code_refl⟩
def red2528 : Term Key := (.sub (.arg (.name .B)) (.arg (.name .b)))
def red2530 : Term Key := (.add (.sub .one (.arg (.name .B))) (.mul red2528 (.sub .one (.atom Dict.k0))))
def red2532 : Term Key := (.mul red2530 (.arg (.name .fac)))
def red2527 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k3))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k3))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one red2310)) (.mul .one (.atom Dict.k3))) (.arg (.name .m)))) .zero))
def red2538 : Term Key := (.div (.sub (.add (.mul red2532 .zero) (.mul (.arg (.name .b)) (.atom Dict.k1))) (.mul (.arg (.name .B)) red2527)) (.sub .one (.arg (.name .B))))
def red2543 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one red2538)) (.mul (.arg (.name .B)) (.mul .one red2527)))
def red2546 : Term Key := (.mul .one (.add (.sub .one (.arg (.name .b))) (.mul (.arg (.name .b)) (.atom Dict.k0))))
def red2553 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one red2310)) (.mul (.mul (.arg (.rank .prev)) .one) red2310)) (.arg (.name .m)))) .zero)
def red2557 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one red2546)) (.mul (.arg (.name .B)) (.mul .one red2553)))
def entry446 : Entry := ⟨(.first 3 3),(.mul (.arg (.name .b)) (.sub red2543 (.mul red2557 (.mul .one red2212)))),fun _ _ => by code_refl⟩
def red2562 : Term Key := (.mul .one (.mul .one (.atom Dict.k3)))
def red2575 : Term Key := (.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2562) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k3)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.mul .one red2310))) red2562) (.arg (.name .m)))) .zero)) (.mul (.mul .one (.mul .one red2310)) (.mul .one red2212)))
def entry447 : Entry := ⟨(.first 4 0),red2575,fun _ _ => by code_refl⟩
def red2588 : Term Key := (.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2245) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k20)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.mul .one red2310))) red2245) (.arg (.name .m)))) .zero)) (.mul (.mul .one (.mul .one red2310)) (.mul .one red2208)))
def entry448 : Entry := ⟨(.first 4 1),red2588,fun _ _ => by code_refl⟩
def red2589 : Term Key := (.mul .one (.mul .one (.atom Dict.k21)))
def red2602 : Term Key := (.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2589) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k21)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.mul .one red2310))) red2589) (.arg (.name .m)))) .zero)) (.mul (.mul .one (.mul .one red2310)) (.mul .one red2224)))
def entry449 : Entry := ⟨(.first 4 2),red2602,fun _ _ => by code_refl⟩
def entry450 : Entry := ⟨(.first 4 3),(.mul (.arg (.name .b)) red2575),fun _ _ => by code_refl⟩
def entry451 : Entry := ⟨(.first 4 4),(.atom Dict.k2),fun _ _ => by code_refl⟩
def red2605 : Term Key := (.mul .one (.mul .one (.atom Dict.k22)))
def red2618 : Term Key := (.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2605) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k22)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) red2562) red2605) (.arg (.name .m)))) .zero)) (.mul red2562 (.mul .one red2212)))
def entry452 : Entry := ⟨(.first 5 0),red2618,fun _ _ => by code_refl⟩
def entry453 : Entry := ⟨(.first 5 1),(.sub (.add red2254 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) red2562) red2248) (.arg (.name .m)))) .zero)) (.mul red2562 (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2627 : Term Key := (.mul .one (.mul .one (.atom Dict.k24)))
def entry454 : Entry := ⟨(.first 5 2),(.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2627) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k24)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) red2562) red2627) (.arg (.name .m)))) .zero)) (.mul red2562 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry455 : Entry := ⟨(.first 5 3),(.mul (.arg (.name .b)) red2618),fun _ _ => by code_refl⟩
def entry456 : Entry := ⟨Dict.k46,(.atom Dict.k46),fun _ _ => by code_refl⟩
def entry457 : Entry := ⟨Dict.k47,(.atom Dict.k47),fun _ _ => by code_refl⟩
def red2644 : Term Key := (.mul .one (.mul .one (.atom Dict.k25)))
def red2657 : Term Key := (.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2644) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k25)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) red2605) red2644) (.arg (.name .m)))) .zero)) (.mul red2605 (.mul .one red2212)))
def entry458 : Entry := ⟨(.first 6 0),red2657,fun _ _ => by code_refl⟩
def red2658 : Term Key := (.mul .one (.mul .one (.atom Dict.k26)))
def entry459 : Entry := ⟨(.first 6 1),(.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2658) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k26)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) red2605) red2658) (.arg (.name .m)))) .zero)) (.mul red2605 (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2672 : Term Key := (.mul .one (.mul .one (.atom Dict.k27)))
def entry460 : Entry := ⟨(.first 6 2),(.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2672) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k27)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) red2605) red2672) (.arg (.name .m)))) .zero)) (.mul red2605 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry461 : Entry := ⟨(.first 6 3),(.mul (.arg (.name .b)) red2657),fun _ _ => by code_refl⟩
def entry462 : Entry := ⟨Dict.k48,(.atom Dict.k48),fun _ _ => by code_refl⟩
def entry463 : Entry := ⟨Dict.k49,(.atom Dict.k49),fun _ _ => by code_refl⟩
def entry464 : Entry := ⟨Dict.k50,(.atom Dict.k50),fun _ _ => by code_refl⟩
def red2691 : Term Key := (.sub red2374 (.mul red2543 (.mul .one red2212)))
def entry465 : Entry := ⟨(.first 7 0),red2691,fun _ _ => by code_refl⟩
def red2694 : Term Key := (.mul .one (.mul .one (.atom Dict.k30)))
def red2699 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k23))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k23))) (.arg (.name .m))))
def red2703 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k20))) (.mul .one (.atom Dict.k23))) (.arg (.name .m))))
def red2706 : Term Key := (.add red2699 (.add red2332 (.add red2703 red2337)))
def red2710 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2694) (.mul (.arg (.name .B)) (.mul .one red2706)))
def entry466 : Entry := ⟨(.first 7 1),(.sub red2710 (.mul red2543 (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2715 : Term Key := (.mul .one (.mul .one (.atom Dict.k31)))
def red2720 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k24))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k24))) (.arg (.name .m))))
def red2724 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k21))) (.mul .one (.atom Dict.k24))) (.arg (.name .m))))
def red2727 : Term Key := (.add red2720 (.add red2402 (.add red2724 red2411)))
def red2731 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2715) (.mul (.arg (.name .B)) (.mul .one red2727)))
def entry467 : Entry := ⟨(.first 7 2),(.sub red2731 (.mul red2543 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry468 : Entry := ⟨(.first 7 3),(.mul (.arg (.name .b)) red2691),fun _ _ => by code_refl⟩
def entry469 : Entry := ⟨Dict.k51,(.atom Dict.k51),fun _ _ => by code_refl⟩
def entry470 : Entry := ⟨Dict.k52,(.atom Dict.k52),fun _ _ => by code_refl⟩
def entry471 : Entry := ⟨Dict.k53,(.atom Dict.k53),fun _ _ => by code_refl⟩
def entry472 : Entry := ⟨Dict.k54,(.atom Dict.k54),fun _ _ => by code_refl⟩
def red2744 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k20))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k20))) (.arg (.name .m)))) red2367)
def red2750 : Term Key := (.div (.sub (.add (.mul red2532 (.atom Dict.k1)) (.mul (.arg (.name .b)) (.atom Dict.k16))) (.mul (.arg (.name .B)) red2744)) (.sub .one (.arg (.name .B))))
def red2755 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one red2750)) (.mul (.arg (.name .B)) (.mul .one red2744)))
def red2757 : Term Key := (.sub red2710 (.mul red2755 (.mul .one red2212)))
def entry473 : Entry := ⟨(.first 8 0),red2757,fun _ _ => by code_refl⟩
def red2760 : Term Key := (.mul .one (.mul .one (.atom Dict.k33)))
def red2767 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k34))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k34))) (.arg (.name .m)))) (.add red2406 (.add red2406 red2411)))
def entry474 : Entry := ⟨(.first 8 1),(.sub (.add (.mul (.sub .one (.arg (.name .B))) red2760) (.mul (.arg (.name .B)) (.mul .one red2767))) (.mul red2755 (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2776 : Term Key := (.mul .one (.mul .one (.atom Dict.k35)))
def red2785 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k20))) (.mul .one (.atom Dict.k36))) (.arg (.name .m))))
def red2788 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k36))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k36))) (.arg (.name .m)))) (.add red2785 red2464)))
def red2791 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2776) (.mul (.arg (.name .B)) red2788))
def entry475 : Entry := ⟨(.first 8 2),(.sub red2791 (.mul red2755 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry476 : Entry := ⟨(.first 8 3),(.mul (.arg (.name .b)) red2757),fun _ _ => by code_refl⟩
def entry477 : Entry := ⟨Dict.k55,(.atom Dict.k55),fun _ _ => by code_refl⟩
def entry478 : Entry := ⟨Dict.k56,(.atom Dict.k56),fun _ _ => by code_refl⟩
def entry479 : Entry := ⟨Dict.k57,(.atom Dict.k57),fun _ _ => by code_refl⟩
def entry480 : Entry := ⟨Dict.k58,(.atom Dict.k58),fun _ _ => by code_refl⟩
def entry481 : Entry := ⟨Dict.k59,(.atom Dict.k59),fun _ _ => by code_refl⟩
def red2805 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k21))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k21))) (.arg (.name .m)))) red2337)
def red2811 : Term Key := (.div (.sub (.add (.mul red2532 (.atom Dict.k16)) (.mul (.arg (.name .b)) (.atom Dict.k17))) (.mul (.arg (.name .B)) red2805)) (.sub .one (.arg (.name .B))))
def red2816 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one red2811)) (.mul (.arg (.name .B)) (.mul .one red2805)))
def red2818 : Term Key := (.sub red2731 (.mul red2816 (.mul .one red2212)))
def entry482 : Entry := ⟨(.first 9 0),red2818,fun _ _ => by code_refl⟩
def entry483 : Entry := ⟨(.first 9 1),(.sub red2791 (.mul red2816 (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2823 : Term Key := (.mul .one (.mul .one (.atom Dict.k38)))
def red2836 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k21))) (.mul .one (.atom Dict.k39))) (.arg (.name .m))))
def red2841 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k19) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k40))) (.arg (.name .m)))) .zero)
def red2845 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k39))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k39))) (.arg (.name .m)))) (.add red2836 (.add red2836 red2841))))
def entry484 : Entry := ⟨(.first 9 2),(.sub (.add (.mul (.sub .one (.arg (.name .B))) red2823) (.mul (.arg (.name .B)) red2845)) (.mul red2816 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry485 : Entry := ⟨(.first 9 3),(.mul (.arg (.name .b)) red2818),fun _ _ => by code_refl⟩
def entry486 : Entry := ⟨Dict.k60,(.atom Dict.k60),fun _ _ => by code_refl⟩
def entry487 : Entry := ⟨Dict.k61,(.atom Dict.k61),fun _ _ => by code_refl⟩
def entry488 : Entry := ⟨Dict.k62,(.atom Dict.k62),fun _ _ => by code_refl⟩
def entry489 : Entry := ⟨Dict.k63,(.atom Dict.k63),fun _ _ => by code_refl⟩
def entry490 : Entry := ⟨Dict.k64,(.atom Dict.k64),fun _ _ => by code_refl⟩
def entry491 : Entry := ⟨Dict.k65,(.atom Dict.k65),fun _ _ => by code_refl⟩
def entry492 : Entry := ⟨Dict.k2,(.atom Dict.k2),fun _ _ => by code_refl⟩
def red2918 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2553) red2527) .zero)
def red2933 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2527) red2370) .zero)
def red2882 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2553) red2744) .zero)
def red2954 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2918) red2933) (.add red2882 .zero))
def red2968 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2370) red2344) .zero)
def red2890 : Term Key := (.add red2699 (.add red2703 (.add red2332 red2337)))
def red2893 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2527) red2890) .zero)
def red2972 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2933) red2968) (.add red2893 .zero))
def red2927 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2744) red2706) .zero)
def red2869 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red2553) red2805) .zero)
def red2930 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2918) red2927) (.add red2869 .zero))
def red2897 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2882) red2893) (.add red2869 .zero))
def red2977 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2954) red2972) (.add red2930 (.add red2897 .zero)))
def red2988 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k25))) (.mul .one (.atom Dict.k28))) (.arg (.name .m))))
def red2899 : Term Key := (.add red2394 (.add red2402 (.add red2402 red2411)))
def red3000 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k28))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k28))) (.arg (.name .m)))) (.add red2988 (.add red2988 (.add red2394 (.add red2988 (.add red2394 (.add red2394 (.add red2402 (.add red2988 (.add red2394 (.add red2394 (.add red2402 red2899))))))))))))
def red2903 : Term Key := (.add red2390 (.add red2398 (.add red2398 (.add red2406 red2899))))
def red2906 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2370) red2903) .zero)
def red2939 : Term Key := (.add red2390 (.add red2398 (.add red2394 (.add red2402 (.add red2398 (.add red2406 (.add red2402 red2411)))))))
def red2872 : Term Key := (.add red2720 (.add red2724 (.add red2402 red2411)))
def red2875 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red2527) red2872) .zero)
def red2945 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2933) (.sub (.sub (.mul (.div .zero red272) red2890) red2939) .zero)) (.add red2875 .zero))
def red2910 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2893) red2906) (.add red2875 .zero))
def red2885 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2744) red2767) .zero)
def red2863 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k32))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k32))) (.arg (.name .m)))) red2411)
def red2866 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k17) red272) red2553) red2863) .zero)
def red2924 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red2918) (.sub (.sub (.mul (.div .zero red272) red2805) red2727) .zero)) (.add red2866 .zero))
def red2879 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2869) red2875) (.add red2866 .zero))
def red2965 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2954) (.sub (.sub (.mul (.div .zero red272) red2927) (.sub (.sub (.mul (.div .zero red272) red2706) red2418) .zero)) (.add red2885 .zero))) (.add red2924 (.add red2879 .zero)))
def red2888 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2882) red2885) (.add red2866 .zero))
def red2950 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2930) red2945) (.add red2924 (.add red2888 .zero)))
def red2915 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2897) red2910) (.add red2888 (.add red2879 .zero)))
def red3023 : Term Key := (.mul (.arg (.prob .off .here 3)) red2950)
def red3024 : Term Key := (.mul (.arg (.prob .off .here 3)) red2915)
def red3027 : Term Key := (.mul (.arg (.prob .off .here 2)) red2888)
def red3028 : Term Key := (.mul (.arg (.prob .off .here 2)) red2879)
def red3031 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red2866) .zero)
def red3035 : Term Key := (.add red3024 (.add red3027 (.add red3028 (.add red3028 red3031))))
def red3045 : Term Key := (.add (.mul (.arg (.prob .off .here 4)) (.sub (.sub (.mul (.div .zero red272) red2977) (.sub (.sub (.mul (.div .zero red272) red2972) (.sub (.sub (.mul (.div .zero red272) red2968) (.sub (.sub (.mul (.div .zero red272) red2344) red3000) .zero)) (.add red2906 .zero))) (.add red2945 (.add red2910 .zero)))) (.add red2965 (.add red2950 (.add red2915 .zero))))) (.add (.mul (.arg (.prob .off .here 3)) red2965) (.add red3023 (.add red3024 (.add red3023 (.add (.mul (.arg (.prob .off .here 2)) red2924) (.add red3027 (.add red3024 (.add red3027 (.add red3028 red3035))))))))))
def red3048 : Term Key := (.add (.mul (.arg (.prob .all .here 0)) .one) .zero)
def red3109 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3048) red2212) .zero)
def red3124 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2212) red2209) .zero)
def red3068 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3048) red2208) .zero)
def red3147 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3109) red3124) (.add red3068 .zero))
def red3076 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2200) (.add red2218 .zero))
def red3169 : Term Key := (.sub (.mul (.div .zero red272) red2203) (.add red3076 (.add red2221 .zero)))
def red3077 : Term Key := (.mul (.arg (.prob .all .here 2)) red3076)
def red3173 : Term Key := (.add (.mul (.arg (.prob .all .here 3)) red3169) (.add red3077 (.add red2222 (.add red2222 red2224))))
def red3176 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2209) red3173) .zero)
def red3081 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2212) (.add red3077 red2224)) .zero)
def red3180 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3124) red3176) (.add red3081 .zero))
def red3118 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2208) (.add red2222 red2224)) .zero)
def red3054 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red3048) red2224) .zero)
def red3121 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3109) red3118) (.add red3054 .zero))
def red3085 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3068) red3081) (.add red3054 .zero))
def red3185 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3147) red3180) (.add red3121 (.add red3085 .zero)))
def red3056 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2200) (.add red2232 .zero))
def red3089 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2203) (.add red3056 (.add red2485 .zero)))
def red3128 : Term Key := (.sub (.mul (.div .zero red272) red3076) (.add red3056 (.add red2235 .zero)))
def red3150 : Term Key := (.sub (.mul (.div .zero red272) red2221) (.add red2235 (.add red2485 .zero)))
def red3190 : Term Key := (.sub (.mul (.div .zero red272) red3169) (.add red3089 (.add red3128 (.add red3150 .zero))))
def red3091 : Term Key := (.mul (.arg (.prob .all .here 3)) red3089)
def red3129 : Term Key := (.mul (.arg (.prob .all .here 3)) red3128)
def red3151 : Term Key := (.mul (.arg (.prob .all .here 3)) red3150)
def red3057 : Term Key := (.mul (.arg (.prob .all .here 2)) red3056)
def red3154 : Term Key := (.add red3151 (.add red2236 (.add red2486 (.add red2486 red2238))))
def red3202 : Term Key := (.add (.mul (.arg (.prob .all .here 4)) red3190) (.add red3091 (.add red3129 (.add red3151 (.add red3129 (.add red3057 (.add red2236 (.add red3151 (.add red2236 (.add red2486 red3154))))))))))
def red3097 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2209) (.add red3091 (.add red3057 (.add red2486 (.add red2236 red2238))))) .zero)
def red3061 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red2212) (.add red3057 red2238)) .zero)
def red3138 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3124) (.sub (.sub (.mul (.div .zero red272) (.add red3077 red2224)) (.add red3129 (.add red3057 (.add red2236 (.add red2486 red2238))))) .zero)) (.add red3061 .zero))
def red3101 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3081) red3097) (.add red3061 .zero))
def red3071 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2208) (.add red2236 red2238)) .zero)
def red3051 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k17) red272) red3048) red2238) .zero)
def red3115 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red3109) (.sub (.sub (.mul (.div .zero red272) red2224) (.add red2486 red2238)) .zero)) (.add red3051 .zero))
def red3065 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3054) red3061) (.add red3051 .zero))
def red3165 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3147) (.sub (.sub (.mul (.div .zero red272) red3118) (.sub (.sub (.mul (.div .zero red272) (.add red2222 red2224)) red3154) .zero)) (.add red3071 .zero))) (.add red3115 (.add red3065 .zero)))
def red3074 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3068) red3071) (.add red3051 .zero))
def red3143 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3121) red3138) (.add red3115 (.add red3074 .zero)))
def red3106 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3085) red3101) (.add red3074 (.add red3065 .zero)))
def red3223 : Term Key := (.mul (.arg (.prob .off .here 3)) red3143)
def red3224 : Term Key := (.mul (.arg (.prob .off .here 3)) red3106)
def red3226 : Term Key := (.mul (.arg (.prob .off .here 2)) red3074)
def red3227 : Term Key := (.mul (.arg (.prob .off .here 2)) red3065)
def red3229 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3051) .zero)
def red3233 : Term Key := (.add red3224 (.add red3226 (.add red3227 (.add red3227 red3229))))
def red3243 : Term Key := (.add (.mul (.arg (.prob .off .here 4)) (.sub (.sub (.mul (.div .zero red272) red3185) (.sub (.sub (.mul (.div .zero red272) red3180) (.sub (.sub (.mul (.div .zero red272) red3176) (.sub (.sub (.mul (.div .zero red272) red3173) red3202) .zero)) (.add red3097 .zero))) (.add red3138 (.add red3101 .zero)))) (.add red3165 (.add red3143 (.add red3106 .zero))))) (.add (.mul (.arg (.prob .off .here 3)) red3165) (.add red3223 (.add red3224 (.add red3223 (.add (.mul (.arg (.prob .off .here 2)) red3115) (.add red3226 (.add red3224 (.add red3226 (.add red3227 red3233))))))))))
def red3248 : Term Key := (.neg (.div (.sub red3045 (.mul red3243 red2310)) (.arg (.name .rho))))
def red3252 : Term Key := (.mul .one (.mul .one (.atom Dict.k212)))
def entry493 : Entry := ⟨(.moment .d (.field .J [1,1,1,1])),(.mul .one (.sub (.mul .one red3248) red3252)),fun _ _ => by code_refl⟩
def red3257 : Term Key := (.mul (.arg (.prob .off .here 2)) red2897)
def red3259 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red2869) .zero)
def red3266 : Term Key := (.mul (.arg (.prob .off .here 2)) red3085)
def red3268 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3054) .zero)
def red3272 : Term Key := (.add (.mul (.arg (.prob .off .here 3)) red3185) (.add (.mul (.arg (.prob .off .here 2)) red3121) (.add red3266 (.add red3266 red3268))))
def red3276 : Term Key := (.neg (.div (.sub (.add (.mul (.arg (.prob .off .here 3)) red2977) (.add (.mul (.arg (.prob .off .here 2)) red2930) (.add red3257 (.add red3257 red3259)))) (.mul red3272 red2310)) (.arg (.name .rho))))
def red3280 : Term Key := (.mul .one (.mul .one (.atom Dict.k206)))
def entry494 : Entry := ⟨(.moment .d (.field .J [1,1,1])),(.mul .one (.sub (.mul .one red3276) red3280)),fun _ _ => by code_refl⟩
def red3286 : Term Key := (.neg (.div (.sub red3035 (.mul red3233 red2310)) (.arg (.name .rho))))
def red3290 : Term Key := (.mul .one (.mul .one (.atom Dict.k243)))
def entry495 : Entry := ⟨(.moment .d (.field .J [1,1,2])),(.mul .one (.sub (.mul .one red3286) red3290)),fun _ _ => by code_refl⟩
def red3295 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red2882) .zero)
def red3299 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3068) .zero)
def red3300 : Term Key := (.add (.mul (.arg (.prob .off .here 2)) red3147) red3299)
def red3304 : Term Key := (.neg (.div (.sub (.add (.mul (.arg (.prob .off .here 2)) red2954) red3295) (.mul red3300 red2310)) (.arg (.name .rho))))
def red3308 : Term Key := (.mul .one (.mul .one (.atom Dict.k122)))
def entry496 : Entry := ⟨(.moment .d (.field .J [1,1])),(.mul .one (.sub (.mul .one red3304) red3308)),fun _ _ => by code_refl⟩
def red3314 : Term Key := (.neg (.div (.sub (.add red3257 red3259) (.mul (.add red3266 red3268) red2310)) (.arg (.name .rho))))
def red3318 : Term Key := (.mul .one (.mul .one (.atom Dict.k207)))
def entry497 : Entry := ⟨(.moment .d (.field .J [1,2])),(.mul .one (.sub (.mul .one red3314) red3318)),fun _ _ => by code_refl⟩
def red3324 : Term Key := (.neg (.div (.sub (.add red3028 red3031) (.mul (.add red3227 red3229) red2310)) (.arg (.name .rho))))
def red3328 : Term Key := (.mul .one (.mul .one (.atom Dict.k244)))
def entry498 : Entry := ⟨(.moment .d (.field .J [1,3])),(.mul .one (.sub (.mul .one red3324) red3328)),fun _ _ => by code_refl⟩
def red3334 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3109) .zero)
def red3338 : Term Key := (.neg (.div (.sub (.add (.mul (.arg (.prob .off .here 1)) red2918) .zero) (.mul red3334 red2310)) (.arg (.name .rho))))
def red3342 : Term Key := (.mul .one (.mul .one (.atom Dict.k90)))
def entry499 : Entry := ⟨(.moment .d (.field .J [1])),(.mul .one (.sub (.mul .one red3338) red3342)),fun _ _ => by code_refl⟩
def red3350 : Term Key := (.neg (.div (.sub (.add red3027 red3031) (.mul (.add red3226 red3229) red2310)) (.arg (.name .rho))))
def red3354 : Term Key := (.mul .one (.mul .one (.atom Dict.k245)))
def entry500 : Entry := ⟨(.moment .d (.field .J [2,2])),(.mul .one (.sub (.mul .one red3350) red3354)),fun _ _ => by code_refl⟩
def red3360 : Term Key := (.neg (.div (.sub red3295 (.mul red3299 red2310)) (.arg (.name .rho))))
def red3364 : Term Key := (.mul .one (.mul .one (.atom Dict.k97)))
def entry501 : Entry := ⟨(.moment .d (.field .J [2])),(.mul .one (.sub (.mul .one red3360) red3364)),fun _ _ => by code_refl⟩
def red3370 : Term Key := (.neg (.div (.sub red3259 (.mul red3268 red2310)) (.arg (.name .rho))))
def red3374 : Term Key := (.mul .one (.mul .one (.atom Dict.k105)))
def entry502 : Entry := ⟨(.moment .d (.field .J [3])),(.mul .one (.sub (.mul .one red3370) red3374)),fun _ _ => by code_refl⟩

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup04

/- Erdos1020General/CodeLookup05.lean -/
section FileCodeLookup05
/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red3380 : Term Key := (.neg (.div (.sub red3031 (.mul red3229 red2310)) (.arg (.name .rho))))
def red3384 : Term Key := (.mul .one (.mul .one (.atom Dict.k246)))
def entry503 : Entry := ⟨(.moment .d (.field .J [4])),(.mul .one (.sub (.mul .one red3380) red3384)),fun _ _ => by code_refl⟩
def red3391 : Term Key := (.add (.mul (.arg (.prob .off .here 0)) red3048) .zero)
def red3395 : Term Key := (.neg (.div (.sub (.add (.mul (.arg (.prob .off .here 0)) red2553) .zero) (.mul red3391 red2310)) (.arg (.name .rho))))
def red3404 : Term Key := (.div (.mul (.neg red2528) (.sub .one (.atom Dict.k0))) (.mul (.arg (.name .rho)) (.arg (.name .b))))
def red3411 : Term Key := (.mul .one (.div (.sub (.mul (.arg (.name .b)) (.sub (.mul .one (.atom Dict.k5)) (.mul red3404 red2310))) (.mul (.arg (.name .B)) (.mul .one (.atom Dict.k6)))) (.sub .one (.arg (.name .B)))))
def entry504 : Entry := ⟨(.moment .d (.field .J [])),(.mul .one (.sub (.mul .one red3395) red3411)),fun _ _ => by code_refl⟩
def red3416 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2546) (.mul (.arg (.name .B)) red2553))
def red3434 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2538) (.mul (.arg (.name .B)) red2527))
def red3489 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3416) red3434) .zero)
def red3471 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one (.atom Dict.k29))) (.mul (.arg (.name .B)) red2370))
def red3508 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3434) red3471) .zero)
def red3446 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2750) (.mul (.arg (.name .B)) red2744))
def red3449 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3416) red3446) .zero)
def red3525 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3489) red3508) (.add red3449 .zero))
def red3541 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one (.atom Dict.k41))) (.mul (.arg (.name .B)) red2344))
def red3544 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3471) red3541) .zero)
def red3459 : Term Key := (.mul (.sub .one (.arg (.name .B))) (.mul .one (.atom Dict.k30)))
def red3461 : Term Key := (.add red3459 (.mul (.arg (.name .B)) red2890))
def red3464 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3434) red3461) .zero)
def red3548 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3508) red3544) (.add red3464 .zero))
def red3499 : Term Key := (.add red3459 (.mul (.arg (.name .B)) red2706))
def red3502 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3446) red3499) .zero)
def red3429 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2811) (.mul (.arg (.name .B)) red2805))
def red3432 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red3416) red3429) .zero)
def red3505 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3489) red3502) (.add red3432 .zero))
def red3468 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3449) red3464) (.add red3432 .zero))
def red3553 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3525) red3548) (.add red3505 (.add red3468 .zero)))
def red3472 : Term Key := (.mul (.sub .one (.arg (.name .B))) (.mul .one (.atom Dict.k42)))
def red3477 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3471) (.add red3472 (.mul (.arg (.name .B)) red2903))) .zero)
def red3435 : Term Key := (.mul (.sub .one (.arg (.name .B))) (.mul .one (.atom Dict.k31)))
def red3440 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red3434) (.add red3435 (.mul (.arg (.name .B)) red2872))) .zero)
def red3516 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3508) (.sub (.sub (.mul (.div .zero red272) red3461) (.add red3472 (.mul (.arg (.name .B)) red2939))) .zero)) (.add red3440 .zero))
def red3481 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3464) red3477) (.add red3440 .zero))
def red3455 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3446) (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one (.atom Dict.k33))) (.mul (.arg (.name .B)) red2767))) .zero)
def red3422 : Term Key := (.div (.sub (.add (.mul red2532 (.atom Dict.k17)) (.mul (.arg (.name .b)) (.atom Dict.k18))) (.mul (.arg (.name .B)) red2863)) (.sub .one (.arg (.name .B))))
def red3427 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k17) red272) red3416) (.add (.mul (.sub .one (.arg (.name .B))) red3422) (.mul (.arg (.name .B)) red2863))) .zero)
def red3497 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red3489) (.sub (.sub (.mul (.div .zero red272) red3429) (.add red3435 (.mul (.arg (.name .B)) red2727))) .zero)) (.add red3427 .zero))
def red3444 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3432) red3440) (.add red3427 .zero))
def red3538 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3525) (.sub (.sub (.mul (.div .zero red272) red3502) (.sub (.sub (.mul (.div .zero red272) red3499) (.add red3472 (.mul (.arg (.name .B)) red2418))) .zero)) (.add red3455 .zero))) (.add red3497 (.add red3444 .zero)))
def red3458 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3449) red3455) (.add red3427 .zero))
def red3521 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3505) red3516) (.add red3497 (.add red3458 .zero)))
def red3486 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3468) red3481) (.add red3458 (.add red3444 .zero)))
def red3576 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3553) (.sub (.sub (.mul (.div .zero red272) red3548) (.sub (.sub (.mul (.div .zero red272) red3544) (.sub (.sub (.mul (.div .zero red272) red3541) (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one (.atom Dict.k45))) (.mul (.arg (.name .B)) red3000))) .zero)) (.add red3477 .zero))) (.add red3516 (.add red3481 .zero)))) (.add red3538 (.add red3521 (.add red3486 .zero))))
def red3579 : Term Key := (.mul (.arg (.prob .off .here 3)) red3521)
def red3580 : Term Key := (.mul (.arg (.prob .off .here 3)) red3486)
def red3582 : Term Key := (.mul (.arg (.prob .off .here 2)) red3458)
def red3583 : Term Key := (.mul (.arg (.prob .off .here 2)) red3444)
def red3585 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3427) .zero)
def red3589 : Term Key := (.add red3580 (.add red3582 (.add red3583 (.add red3583 red3585))))
def red3605 : Term Key := (.sub (.mul red3404 red3202) (.div (.div (.sub (.add (.mul (.arg (.prob .off .here 4)) red3576) (.add (.mul (.arg (.prob .off .here 3)) red3538) (.add red3579 (.add red3580 (.add red3579 (.add (.mul (.arg (.prob .off .here 2)) red3497) (.add red3582 (.add red3580 (.add red3582 (.add red3583 red3589)))))))))) (.mul red3243 red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3609 : Term Key := (.mul .one (.mul .one (.atom Dict.k211)))
def entry505 : Entry := ⟨(.moment .d (.field .U [1,1,1,1])),(.mul .one (.sub (.mul .one red3605) red3609)),fun _ _ => by code_refl⟩
def red3614 : Term Key := (.mul (.arg (.prob .off .here 2)) red3468)
def red3616 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3432) .zero)
def red3626 : Term Key := (.sub (.mul red3404 red3173) (.div (.div (.sub (.add (.mul (.arg (.prob .off .here 3)) red3553) (.add (.mul (.arg (.prob .off .here 2)) red3505) (.add red3614 (.add red3614 red3616)))) (.mul red3272 red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3630 : Term Key := (.mul .one (.mul .one (.atom Dict.k204)))
def entry506 : Entry := ⟨(.moment .d (.field .U [1,1,1])),(.mul .one (.sub (.mul .one red3626) red3630)),fun _ _ => by code_refl⟩
def red3638 : Term Key := (.sub (.mul red3404 red3154) (.div (.div (.sub red3589 (.mul red3233 red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3642 : Term Key := (.mul .one (.mul .one (.atom Dict.k239)))
def entry507 : Entry := ⟨(.moment .d (.field .U [1,1,2])),(.mul .one (.sub (.mul .one red3638) red3642)),fun _ _ => by code_refl⟩
def red3647 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3449) .zero)
def red3654 : Term Key := (.sub (.mul red3404 red2209) (.div (.div (.sub (.add (.mul (.arg (.prob .off .here 2)) red3525) red3647) (.mul red3300 red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3658 : Term Key := (.mul .one (.mul .one (.atom Dict.k120)))
def entry508 : Entry := ⟨(.moment .d (.field .U [1,1])),(.mul .one (.sub (.mul .one red3654) red3658)),fun _ _ => by code_refl⟩
def red3666 : Term Key := (.sub (.mul red3404 (.add red2222 red2224)) (.div (.div (.sub (.add red3614 red3616) (.mul (.add red3266 red3268) red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3670 : Term Key := (.mul .one (.mul .one (.atom Dict.k205)))
def entry509 : Entry := ⟨(.moment .d (.field .U [1,2])),(.mul .one (.sub (.mul .one red3666) red3670)),fun _ _ => by code_refl⟩
def red3678 : Term Key := (.sub (.mul red3404 (.add red2486 red2238)) (.div (.div (.sub (.add red3583 red3585) (.mul (.add red3227 red3229) red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3682 : Term Key := (.mul .one (.mul .one (.atom Dict.k240)))
def entry510 : Entry := ⟨(.moment .d (.field .U [1,3])),(.mul .one (.sub (.mul .one red3678) red3682)),fun _ _ => by code_refl⟩
def red3692 : Term Key := (.sub (.mul red3404 red2212) (.div (.div (.sub (.add (.mul (.arg (.prob .off .here 1)) red3489) .zero) (.mul red3334 red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3696 : Term Key := (.mul .one (.mul .one (.atom Dict.k88)))
def entry511 : Entry := ⟨(.moment .d (.field .U [1])),(.mul .one (.sub (.mul .one red3692) red3696)),fun _ _ => by code_refl⟩
def red3705 : Term Key := (.sub (.mul red3404 (.add red2236 red2238)) (.div (.div (.sub (.add red3582 red3585) (.mul (.add red3226 red3229) red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3709 : Term Key := (.mul .one (.mul .one (.atom Dict.k241)))
def entry512 : Entry := ⟨(.moment .d (.field .U [2,2])),(.mul .one (.sub (.mul .one red3705) red3709)),fun _ _ => by code_refl⟩
def red3717 : Term Key := (.sub (.mul red3404 red2208) (.div (.div (.sub red3647 (.mul red3299 red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3721 : Term Key := (.mul .one (.mul .one (.atom Dict.k95)))
def entry513 : Entry := ⟨(.moment .d (.field .U [2])),(.mul .one (.sub (.mul .one red3717) red3721)),fun _ _ => by code_refl⟩
def red3729 : Term Key := (.sub (.mul red3404 red2224) (.div (.div (.sub red3616 (.mul red3268 red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3733 : Term Key := (.mul .one (.mul .one (.atom Dict.k103)))
def entry514 : Entry := ⟨(.moment .d (.field .U [3])),(.mul .one (.sub (.mul .one red3729) red3733)),fun _ _ => by code_refl⟩
def red3741 : Term Key := (.sub (.mul red3404 red2238) (.div (.div (.sub red3585 (.mul red3229 red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3745 : Term Key := (.mul .one (.mul .one (.atom Dict.k242)))
def entry515 : Entry := ⟨(.moment .d (.field .U [4])),(.mul .one (.sub (.mul .one red3741) red3745)),fun _ _ => by code_refl⟩
def red3755 : Term Key := (.sub (.mul red3404 red3048) (.div (.div (.sub (.add (.mul (.arg (.prob .off .here 0)) red3416) .zero) (.mul red3391 red2530)) (.arg (.name .rho))) (.arg (.name .b))))
def red3759 : Term Key := (.mul .one (.mul .one (.atom Dict.k4)))
def entry516 : Entry := ⟨(.moment .d (.field .U [])),(.mul .one (.sub (.mul .one red3755) red3759)),fun _ _ => by code_refl⟩
def red4279 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red2200) (.add red2492 .zero))
def red3827 : Term Key := (.sub (.mul (.div .zero red272) red2232) (.add red2492 .zero))
def red4565 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2203) (.add red4279 (.add red3827 .zero)))
def red4001 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2197) (.add red2492 .zero))
def red4342 : Term Key := (.sub (.mul (.div .zero red272) red3056) (.add red4279 (.add red4001 .zero)))
def red3940 : Term Key := (.sub (.mul (.div .zero red272) red2485) (.add red2495 (.add red3827 .zero)))
def red4727 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3169) (.add red4565 (.add red4342 (.add red3940 .zero))))
def red4411 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3076) (.add red4279 (.add red2495 .zero)))
def red4133 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2221) (.add red4001 (.add red3827 .zero)))
def red4643 : Term Key := (.sub (.mul (.div .zero red272) red3089) (.add red4565 (.add red4411 (.add red4133 .zero))))
def red4064 : Term Key := (.sub (.mul (.div .zero red272) red2235) (.add red4001 (.add red2495 .zero)))
def red4489 : Term Key := (.sub (.mul (.div .zero red272) red3128) (.add red4411 (.add red4342 (.add red4064 .zero))))
def red4211 : Term Key := (.sub (.mul (.div .zero red272) red3150) (.add red4133 (.add red4064 (.add red3940 .zero))))
def red4820 : Term Key := (.sub (.mul (.div .zero red272) red3190) (.add red4727 (.add red4643 (.add red4489 (.add red4211 .zero)))))
def red4265 : Term Key := (.sub (.mul (.div (.atom Dict.k18) red272) red2200) (.add red2506 .zero))
def red3791 : Term Key := (.sub (.mul (.div .zero red272) red2492) (.add red2506 .zero))
def red4547 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red2203) (.add red4265 (.add red3791 .zero)))
def red3987 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red2197) (.add red2506 .zero))
def red4294 : Term Key := (.sub (.mul (.div .zero red272) red4279) (.add red4265 (.add red3987 .zero)))
def red3813 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2232) (.add red2506 .zero))
def red3842 : Term Key := (.sub (.mul (.div .zero red272) red3827) (.add red3813 (.add red3791 .zero)))
def red4705 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red3169) (.add red4547 (.add red4294 (.add red3842 .zero))))
def red4393 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red3076) (.add red4265 (.add red3813 .zero)))
def red4115 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2221) (.add red3987 (.add red3791 .zero)))
def red4584 : Term Key := (.sub (.mul (.div .zero red272) red4565) (.add red4547 (.add red4393 (.add red4115 .zero))))
def red4323 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3056) (.add red4265 (.add red2509 .zero)))
def red4016 : Term Key := (.sub (.mul (.div .zero red272) red4001) (.add red3987 (.add red2509 .zero)))
def red4361 : Term Key := (.sub (.mul (.div .zero red272) red4342) (.add red4323 (.add red4294 (.add red4016 .zero))))
def red3921 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2485) (.add red2509 (.add red3791 .zero)))
def red3892 : Term Key := (.sub (.mul (.div .zero red272) red2495) (.add red2509 (.add red3813 .zero)))
def red3959 : Term Key := (.sub (.mul (.div .zero red272) red3940) (.add red3921 (.add red3892 (.add red3842 .zero))))
def red4793 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3190) (.add red4705 (.add red4584 (.add red4361 (.add red3959 .zero)))))
def red4620 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3089) (.add red4547 (.add red4323 (.add red3921 .zero))))
def red4466 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3128) (.add red4393 (.add red4294 (.add red3892 .zero))))
def red4188 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3150) (.add red4115 (.add red4016 (.add red3842 .zero))))
def red4750 : Term Key := (.sub (.mul (.div .zero red272) red4727) (.add red4705 (.add red4620 (.add red4466 (.add red4188 .zero)))))
def red4045 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2235) (.add red3987 (.add red3813 .zero)))
def red4430 : Term Key := (.sub (.mul (.div .zero red272) red4411) (.add red4393 (.add red4323 (.add red4045 .zero))))
def red4152 : Term Key := (.sub (.mul (.div .zero red272) red4133) (.add red4115 (.add red4045 (.add red3921 .zero))))
def red4666 : Term Key := (.sub (.mul (.div .zero red272) red4643) (.add red4620 (.add red4584 (.add red4430 (.add red4152 .zero)))))
def red4083 : Term Key := (.sub (.mul (.div .zero red272) red4064) (.add red4045 (.add red4016 (.add red3892 .zero))))
def red4512 : Term Key := (.sub (.mul (.div .zero red272) red4489) (.add red4466 (.add red4430 (.add red4361 (.add red4083 .zero)))))
def red4234 : Term Key := (.sub (.mul (.div .zero red272) red4211) (.add red4188 (.add red4152 (.add red4083 (.add red3959 .zero)))))
def red4847 : Term Key := (.sub (.mul (.div .zero red272) red4820) (.add red4793 (.add red4750 (.add red4666 (.add red4512 (.add red4234 .zero))))))
def red3769 : Term Key := (.sub (.mul (.div (.atom Dict.k148) red272) .one) .zero)
def red4259 : Term Key := (.sub (.mul (.div (.atom Dict.k19) red272) red2200) (.add red3769 .zero))
def red3777 : Term Key := (.sub (.mul (.div .zero red272) red2506) (.add red3769 .zero))
def red4539 : Term Key := (.sub (.mul (.div (.atom Dict.k18) red272) red2203) (.add red4259 (.add red3777 .zero)))
def red3981 : Term Key := (.sub (.mul (.div (.atom Dict.k18) red272) red2197) (.add red3769 .zero))
def red4272 : Term Key := (.sub (.mul (.div .zero red272) red4265) (.add red4259 (.add red3981 .zero)))
def red3785 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2492) (.add red3769 .zero))
def red3798 : Term Key := (.sub (.mul (.div .zero red272) red3791) (.add red3785 (.add red3777 .zero)))
def red4695 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red3169) (.add red4539 (.add red4272 (.add red3798 .zero))))
def red4385 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red3076) (.add red4259 (.add red3785 .zero)))
def red4107 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red2221) (.add red3981 (.add red3777 .zero)))
def red4556 : Term Key := (.sub (.mul (.div .zero red272) red4547) (.add red4539 (.add red4385 (.add red4107 .zero))))
def red3861 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red2218) (.add red3769 .zero))
def red4285 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4279) (.add red4259 (.add red3861 .zero)))
def red3994 : Term Key := (.sub (.mul (.div .zero red272) red3987) (.add red3981 (.add red3861 .zero)))
def red4303 : Term Key := (.sub (.mul (.div .zero red272) red4294) (.add red4285 (.add red4272 (.add red3994 .zero))))
def red3807 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2232) (.add red3769 .zero))
def red3833 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3827) (.add red3807 (.add red3777 .zero)))
def red3820 : Term Key := (.sub (.mul (.div .zero red272) red3813) (.add red3807 (.add red3785 .zero)))
def red3851 : Term Key := (.sub (.mul (.div .zero red272) red3842) (.add red3833 (.add red3820 (.add red3798 .zero))))
def red4781 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red3190) (.add red4695 (.add red4556 (.add red4303 (.add red3851 .zero)))))
def red4610 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red3089) (.add red4539 (.add red4285 (.add red3833 .zero))))
def red4456 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red3128) (.add red4385 (.add red4272 (.add red3820 .zero))))
def red4178 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red3150) (.add red4107 (.add red3994 (.add red3798 .zero))))
def red4716 : Term Key := (.sub (.mul (.div .zero red272) red4705) (.add red4695 (.add red4610 (.add red4456 (.add red4178 .zero)))))
def red4315 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red3056) (.add red4259 (.add red3807 .zero)))
def red3913 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2485) (.add red3861 (.add red3777 .zero)))
def red4573 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4565) (.add red4539 (.add red4315 (.add red3913 .zero))))
def red4037 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2235) (.add red3981 (.add red3785 .zero)))
def red4402 : Term Key := (.sub (.mul (.div .zero red272) red4393) (.add red4385 (.add red4315 (.add red4037 .zero))))
def red4124 : Term Key := (.sub (.mul (.div .zero red272) red4115) (.add red4107 (.add red4037 (.add red3913 .zero))))
def red4595 : Term Key := (.sub (.mul (.div .zero red272) red4584) (.add red4573 (.add red4556 (.add red4402 (.add red4124 .zero)))))
def red3872 : Term Key := (.sub (.mul (.div .zero red272) red2509) (.add red3861 (.add red3807 .zero)))
def red4350 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4342) (.add red4315 (.add red4272 (.add red3872 .zero))))
def red4007 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4001) (.add red3981 (.add red3807 .zero)))
def red4332 : Term Key := (.sub (.mul (.div .zero red272) red4323) (.add red4315 (.add red4285 (.add red4007 .zero))))
def red4025 : Term Key := (.sub (.mul (.div .zero red272) red4016) (.add red4007 (.add red3994 (.add red3872 .zero))))
def red4372 : Term Key := (.sub (.mul (.div .zero red272) red4361) (.add red4350 (.add red4332 (.add red4303 (.add red4025 .zero)))))
def red3948 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3940) (.add red3913 (.add red3872 (.add red3798 .zero))))
def red3883 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2495) (.add red3861 (.add red3785 .zero)))
def red3930 : Term Key := (.sub (.mul (.div .zero red272) red3921) (.add red3913 (.add red3883 (.add red3833 .zero))))
def red3901 : Term Key := (.sub (.mul (.div .zero red272) red3892) (.add red3883 (.add red3872 (.add red3820 .zero))))
def red3970 : Term Key := (.sub (.mul (.div .zero red272) red3959) (.add red3948 (.add red3930 (.add red3901 (.add red3851 .zero)))))
def red4832 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4820) (.add red4781 (.add red4716 (.add red4595 (.add red4372 (.add red3970 .zero))))))
def red4737 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4727) (.add red4695 (.add red4573 (.add red4350 (.add red3948 .zero)))))
def red4653 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4643) (.add red4610 (.add red4556 (.add red4332 (.add red3930 .zero)))))
def red4499 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4489) (.add red4456 (.add red4402 (.add red4303 (.add red3901 .zero)))))
def red4221 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4211) (.add red4178 (.add red4124 (.add red4025 (.add red3851 .zero)))))
def red4806 : Term Key := (.sub (.mul (.div .zero red272) red4793) (.add red4781 (.add red4737 (.add red4653 (.add red4499 (.add red4221 .zero))))))
def red4419 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4411) (.add red4385 (.add red4285 (.add red3883 .zero))))
def red4141 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4133) (.add red4107 (.add red4007 (.add red3833 .zero))))
def red4631 : Term Key := (.sub (.mul (.div .zero red272) red4620) (.add red4610 (.add red4573 (.add red4419 (.add red4141 .zero)))))
def red4072 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4064) (.add red4037 (.add red3994 (.add red3820 .zero))))
def red4477 : Term Key := (.sub (.mul (.div .zero red272) red4466) (.add red4456 (.add red4419 (.add red4350 (.add red4072 .zero)))))
def red4199 : Term Key := (.sub (.mul (.div .zero red272) red4188) (.add red4178 (.add red4141 (.add red4072 (.add red3948 .zero)))))
def red4763 : Term Key := (.sub (.mul (.div .zero red272) red4750) (.add red4737 (.add red4716 (.add red4631 (.add red4477 (.add red4199 .zero))))))
def red4054 : Term Key := (.sub (.mul (.div .zero red272) red4045) (.add red4037 (.add red4007 (.add red3883 .zero))))
def red4441 : Term Key := (.sub (.mul (.div .zero red272) red4430) (.add red4419 (.add red4402 (.add red4332 (.add red4054 .zero)))))
def red4163 : Term Key := (.sub (.mul (.div .zero red272) red4152) (.add red4141 (.add red4124 (.add red4054 (.add red3930 .zero)))))
def red4679 : Term Key := (.sub (.mul (.div .zero red272) red4666) (.add red4653 (.add red4631 (.add red4595 (.add red4441 (.add red4163 .zero))))))
def red4094 : Term Key := (.sub (.mul (.div .zero red272) red4083) (.add red4072 (.add red4054 (.add red4025 (.add red3901 .zero)))))
def red4525 : Term Key := (.sub (.mul (.div .zero red272) red4512) (.add red4499 (.add red4477 (.add red4441 (.add red4372 (.add red4094 .zero))))))
def red4247 : Term Key := (.sub (.mul (.div .zero red272) red4234) (.add red4221 (.add red4199 (.add red4163 (.add red4094 (.add red3970 .zero))))))
def red4862 : Term Key := (.sub (.mul (.div .zero red272) red4847) (.add red4832 (.add red4806 (.add red4763 (.add red4679 (.add red4525 (.add red4247 .zero)))))))
def red3765 : Term Key := (.sub (.mul (.div (.atom Dict.k164) red272) .one) .zero)
def red4257 : Term Key := (.sub (.mul (.div (.atom Dict.k148) red272) red2200) (.add red3765 .zero))
def red3772 : Term Key := (.sub (.mul (.div .zero red272) red3769) (.add red3765 .zero))
def red4536 : Term Key := (.sub (.mul (.div (.atom Dict.k19) red272) red2203) (.add red4257 (.add red3772 .zero)))
def red3979 : Term Key := (.sub (.mul (.div (.atom Dict.k19) red272) red2197) (.add red3765 .zero))
def red4263 : Term Key := (.sub (.mul (.div .zero red272) red4259) (.add red4257 (.add red3979 .zero)))
def red3774 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2506) (.add red3765 .zero))
def red3781 : Term Key := (.sub (.mul (.div .zero red272) red3777) (.add red3774 (.add red3772 .zero)))
def red4691 : Term Key := (.sub (.mul (.div (.atom Dict.k18) red272) red3169) (.add red4536 (.add red4263 (.add red3781 .zero))))
def red4382 : Term Key := (.sub (.mul (.div (.atom Dict.k18) red272) red3076) (.add red4257 (.add red3774 .zero)))
def red4104 : Term Key := (.sub (.mul (.div (.atom Dict.k18) red272) red2221) (.add red3979 (.add red3772 .zero)))
def red4544 : Term Key := (.sub (.mul (.div .zero red272) red4539) (.add red4536 (.add red4382 (.add red4104 .zero))))
def red3859 : Term Key := (.sub (.mul (.div (.atom Dict.k18) red272) red2218) (.add red3765 .zero))
def red4268 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red4265) (.add red4257 (.add red3859 .zero)))
def red3985 : Term Key := (.sub (.mul (.div .zero red272) red3981) (.add red3979 (.add red3859 .zero)))
def red4277 : Term Key := (.sub (.mul (.div .zero red272) red4272) (.add red4268 (.add red4263 (.add red3985 .zero))))
def red3783 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2492) (.add red3765 .zero))
def red3794 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red3791) (.add red3783 (.add red3772 .zero)))
def red3789 : Term Key := (.sub (.mul (.div .zero red272) red3785) (.add red3783 (.add red3774 .zero)))
def red3803 : Term Key := (.sub (.mul (.div .zero red272) red3798) (.add red3794 (.add red3789 (.add red3781 .zero))))
def red4776 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red3190) (.add red4691 (.add red4544 (.add red4277 (.add red3803 .zero)))))
def red4606 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red3089) (.add red4536 (.add red4268 (.add red3794 .zero))))
def red4452 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red3128) (.add red4382 (.add red4263 (.add red3789 .zero))))
def red4174 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red3150) (.add red4104 (.add red3985 (.add red3781 .zero))))
def red4701 : Term Key := (.sub (.mul (.div .zero red272) red4695) (.add red4691 (.add red4606 (.add red4452 (.add red4174 .zero)))))
def red4312 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red3056) (.add red4257 (.add red3783 .zero)))
def red3910 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) red2485) (.add red3859 (.add red3772 .zero)))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLookup05
