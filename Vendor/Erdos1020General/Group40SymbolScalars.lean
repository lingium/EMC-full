module

public import Vendor.Erdos1020General.Group39SymbolOrder

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/SymbolScalars.lean -/
section FileSymbolScalars
/-! Use one factor per draw in the falling-factorial ratios. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

def ratio (x y : Term Code.Field) : ℕ → Term Code.Field
  | 0 => .one
  | j+1 => .div (.mul (ratio x y j) (.sub x (.nat j))) (.sub y (.nat j))

def argument (a : Wire.Area) (z : Region) : Scalar → Term Code.Field
  | .prob p i n => ratio (rankSize i) (sampleSize p) n
  | v => formula a z v

theorem ratio_eq (s : Wire.Vars) (x y : Term Code.Field) (d : ℕ) :
    interpret s (ratio x y d) =
      Wire.falling (interpret s x) d / Wire.falling (interpret s y) d := by
  induction d with
  | zero =>
    change (1:ℝ) = 1/1
    norm_num
  | succ d ih =>
    change interpret s (ratio x y d) * (interpret s x - d) / (interpret s y - d) = _
    rw [ih,Wire.falling,Wire.falling,div_mul_eq_mul_div,div_div]
    ring

theorem argument_eq (s : Wire.Vars) (a : Wire.Area) (z : Region) (t : Scalar) :
    interpret s (argument a z t) = numeric s a z t := by
  cases t with
  | name k => exact formula_eq s a z (.name k)
  | rank i => exact formula_eq s a z (.rank i)
  | prob p i d => rw [argument,ratio_eq,sampleSize_eq]; rfl

def parameters (D : Bank) (a : Wire.Area) (z : Region) (t : Scalar) : Input :=
  Tape.fold (ops D (fun _ => tag 0))
    (fun i => some (Form.fixed (Frac.numOnly (P.variableAt i)))) (argument a z t)

def arithmetic (a : Wire.Area) (z : Region) :=
  ops Gate.bank (parameters Gate.bank a z)

theorem parameters_ok {s : Point} {D : Bank} (h : Stable D s)
    (a : Wire.Area) (z : Region) (f : Key → ℝ) (t : Scalar) :
    Holds s D f (parameters D a z t) (numeric s.toVars a z t) := by
  rw [← argument_eq]
  have zero : ∀ _i : Scalar, Holds s D f (tag 0) 0 :=
    fun _ => by simpa using Holds.tag_ok s D f 0
  have law := Holds.sound h f (args := fun _ => tag 0) (t := fun _ => 0) zero
  apply law.single
  intro i
  simp [Holds.some_iff]

theorem arithmetic_ok {s : Point} (h : Wire.Safe s.toVars)
    (a : Wire.Area) (z : Region) (f : Key → ℝ) :
    Tape.Sound (arithmetic a z) (Holds s Gate.bank f) (numeric s.toVars a z) f :=
  Holds.sound (Gate.stable h) f (parameters_ok (Gate.stable h) a z f)

end Erdos1020.Symbolic
end FileSymbolScalars

/- Erdos1020General/TapeDefs00.lean -/
section FileTapeDefs00
/-! Shared arithmetic expressions in dependency order. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

def w0 : List Step := [
  (.mul .one (.mul .one (.atom (.input 1203)))), (.mul .one (.mul .one (.atom (.input 1197)))), (.mul .one (.mul .one (.atom (.input 1201)))),
  (.mul .one (.mul .one (.atom (.input 1181)))), (.mul .one (.mul .one (.atom (.input 1178)))), (.mul .one (.mul .one (.atom (.input 1172)))),
  (.mul .one (.mul .one (.atom (.input 1176)))), (.mul .one (.mul .one (.atom (.input 714)))), (.mul .one (.mul .one (.atom (.input 1156)))),
  (.mul .one (.mul .one (.atom (.input 1153)))), (.mul .one (.mul .one (.atom (.input 1155)))), (.mul .one (.mul .one (.atom (.input 1129)))),
  (.mul .one (.mul .one (.atom (.input 1145)))), (.mul .one (.mul .one (.atom (.input 652)))), (.mul .one (.mul .one (.atom (.input 1147)))),
  (.mul .one (.mul .one (.atom (.input 658)))), (.sub .one (.atom (.input 612))), (.mul .one (.mul .one (.atom (.input 1207)))),
  (.mul .one (.mul .one (.atom (.input 1205)))), (.mul .one (.mul .one (.atom (.input 1180)))), (.mul .one (.mul .one (.atom (.input 1351)))),
  (.mul .one (.mul .one (.atom (.input 1345)))), (.mul .one (.mul .one (.atom (.input 1349)))), (.mul .one (.mul .one (.atom (.input 1329)))),
  (.mul .one (.mul .one (.atom (.input 1326)))), (.mul .one (.mul .one (.atom (.input 1320)))), (.mul .one (.mul .one (.atom (.input 1324)))),
  (.mul .one (.mul .one (.atom (.input 716)))), (.mul .one (.atom (.input 614))), (.mul (.arg (.name .r)) .one),
  (.mul .one (.mul .one (.atom (.input 1304)))), (.mul .one (.mul .one (.atom (.input 1301)))), (.mul .one (.mul .one (.atom (.input 1303)))),
  (.mul .one (.mul .one (.atom (.input 1277)))), (.mul .one (.mul .one (.atom (.input 1293)))), (.mul .one (.mul .one (.atom (.input 660)))),
  (.mul .one (.mul .one (.atom (.input 1295)))), (.mul .one (.mul .one (.atom (.input 668)))), (.mul .one (.mul .one (.atom (.input 1355)))),
  (.mul .one (.mul .one (.atom (.input 1353)))), (.mul .one (.mul .one (.atom (.input 1328)))), (.mul .one (.mul .one (.atom (.input 1409)))),
  (.mul .one (.mul .one (.atom (.input 1383)))), (.mul .one (.mul .one (.atom (.input 1407)))), (.mul .one (.mul .one (.atom (.input 1381)))),
  (.mul .one (.mul .one (.atom (.input 1405)))), (.mul .one (.mul .one (.atom (.input 1379)))), (.mul .one (.mul .one (.atom (.input 1404)))),
  (.mul .one (.mul .one (.atom (.input 1377)))), (.mul .one (.mul .one (.atom (.input 1378)))), (.mul .one (.mul .one (.atom (.input 661)))),
  (.mul .one (.mul .one (.atom (.input 1397)))), (.mul .one (.mul .one (.atom (.input 1395)))), (.mul .one (.mul .one (.atom (.input 1393)))),
  (.mul .one (.mul .one (.atom (.input 1390)))), (.mul .one (.mul .one (.atom (.input 1392)))), (.mul .one (.mul .one (.atom (.input 669)))),
  (.mul .one (.mul .one (.atom (.input 1410)))), (.mul .one (.mul .one (.atom (.input 736)))), (.mul .one (.mul .one (.atom (.input 742)))),
  (.sub .zero (.atom (.input 602))), (.sub (.arg (.name .N)) (.arg (.name .r))), (.sub (.atom (.input 4)) (.atom (.input 608))),
  (.sub (.atom (.input 13)) (.atom (.input 695)))]
def w1 : List Step := [
  (.sub (.atom (.input 26)) (.atom (.input 710))), (.add (.mul (.arg (.prob .tail .prev 0)) .one) .zero), (.mul .one (.mul .one (.atom (.input 1497)))),
  (.mul .one (.mul .one (.atom (.input 1494)))), (.mul .one (.mul .one (.atom (.input 1496)))), (.mul .one (.mul .one (.atom (.input 719)))),
  (.mul .one (.mul .one (.atom (.input 1485)))), (.mul .one (.mul .one (.atom (.input 1482)))), (.mul .one (.mul .one (.atom (.input 1484)))),
  (.mul .one (.mul .one (.atom (.input 717)))), (.mul .one (.atom (.input 613))), (.mul (.arg (.rank .prev)) .one),
  (.mul .one (.atom (.input 845))), (.mul .one (.atom (.input 839))), (.mul .one (.atom (.input 841))),
  (.mul .one (.atom (.input 808))), (.mul .one (.atom (.input 824))), (.mul .one (.atom (.input 671))),
  (.mul .one (.atom (.input 831))), (.mul .one (.atom (.input 676))), (.mul .one (.atom (.input 734))),
  (.mul .one (.atom (.input 740))), (.mul .one (.mul .one (.atom (.input 1499)))), (.mul .one (.mul .one (.atom (.input 1498)))),
  (.mul .one (.mul .one (.atom (.input 1486)))), (.mul .one (.mul .one (.atom (.input 1576)))), (.mul .one (.mul .one (.atom (.input 1573)))),
  (.mul .one (.mul .one (.atom (.input 1575)))), (.mul .one (.mul .one (.atom (.input 720)))), (.mul .one (.mul .one (.atom (.input 1564)))),
  (.mul .one (.mul .one (.atom (.input 1561)))), (.mul .one (.mul .one (.atom (.input 1563)))), (.mul .one (.mul .one (.atom (.input 718)))),
  (.sub .one (.atom (.input 615))), (.mul .one (.atom (.input 995))), (.mul .one (.atom (.input 984))),
  (.mul .one (.atom (.input 988))), (.mul .one (.atom (.input 930))), (.mul .one (.atom (.input 962))),
  (.mul .one (.atom (.input 678))), (.mul .one (.atom (.input 972))), (.mul .one (.atom (.input 686))),
  (.mul .one (.atom (.input 737))), (.mul .one (.atom (.input 743))), (.mul .one (.mul .one (.atom (.input 1578)))),
  (.mul .one (.mul .one (.atom (.input 1577)))), (.mul .one (.mul .one (.atom (.input 1565)))), (.mul .one (.mul .one (.atom (.input 1586)))),
  (.mul .one (.mul .one (.atom (.input 1582)))), (.mul .one (.mul .one (.atom (.input 1585)))), (.mul .one (.mul .one (.atom (.input 1581)))),
  (.mul .one (.atom (.input 996))), (.mul .one (.atom (.input 985))), (.mul .one (.atom (.input 994))),
  (.mul .one (.atom (.input 931))), (.mul .one (.atom (.input 964))), (.mul .one (.atom (.input 679))),
  (.mul .one (.mul .one (.atom (.input 1584)))), (.mul .one (.mul .one (.atom (.input 1583)))), (.mul .one (.atom (.input 993))),
  (.mul .one (.atom (.input 963))), (.mul .one (.atom (.input 973))), (.mul .one (.atom (.input 687))),
  (.mul .one (.atom (.input 992)))]
def w2 : List Step := [
  (.mul .one (.atom (.input 738))), (.mul .one (.atom (.input 744))), (.mul .one (.mul .one (.atom (.input 773)))),
  (.mul .one (.mul .one (.atom (.input 713)))), (.mul .one (.mul .one (.atom (.input 774)))), (.mul .one (.mul .one (.atom (.input 715)))),
  (.add (.mul (.arg (.prob .tail .two 0)) .one) .zero), (.mul .one (.mul .one (.atom (.input 869)))), (.mul .one (.mul .one (.atom (.input 866)))),
  (.mul .one (.mul .one (.atom (.input 868)))), (.mul .one (.mul .one (.atom (.input 858)))), (.mul .one (.mul .one (.atom (.input 856)))),
  (.mul .one (.mul .one (.atom (.input 853)))), (.mul .one (.mul .one (.atom (.input 855)))), (.mul .one (.mul .one (.atom (.input 711)))),
  (.add (.arg (.name .m)) .one), (.mul .one (.mul .one (.atom (.input 871)))), (.mul .one (.mul .one (.atom (.input 870)))),
  (.mul .one (.mul .one (.atom (.input 857)))), (.mul .one (.mul .one (.atom (.input 1020)))), (.mul .one (.mul .one (.atom (.input 1017)))),
  (.mul .one (.mul .one (.atom (.input 1019)))), (.mul .one (.mul .one (.atom (.input 1009)))), (.mul .one (.mul .one (.atom (.input 1007)))),
  (.mul .one (.mul .one (.atom (.input 1004)))), (.mul .one (.mul .one (.atom (.input 1006)))), (.mul .one (.mul .one (.atom (.input 712)))),
  (.div .one (.arg (.name .r))), (.mul .one (.mul .one (.atom (.input 1022)))), (.mul .one (.mul .one (.atom (.input 1021)))),
  (.mul .one (.mul .one (.atom (.input 1008)))), (.mul .one (.mul .one (.atom (.input 1033)))), (.mul .one (.mul .one (.atom (.input 1026)))),
  (.mul .one (.mul .one (.atom (.input 1032)))), (.mul .one (.mul .one (.atom (.input 1025)))), (.mul .one (.mul .one (.atom (.input 1028)))),
  (.mul .one (.mul .one (.atom (.input 1027)))), (.mul .one (.atom (.input 14))), (.mul .one (.atom (.input 34))),
  (.mul .one (.atom (.input 133))), (.mul .one (.atom (.input 135))), (.mul .one (.atom (.input 161))),
  (.sub .one (.arg (.name .b))), (.sub .one (.atom (.input 46))), (.mul .one (.atom (.input 27))),
  (.mul .one (.atom (.input 5))), (.mul .one (.atom (.input 19))), (.mul .one (.atom (.input 38))),
  (.sub .one (.arg (.name .B))), (.mul .one (.atom (.input 124))), (.mul .one (.atom (.input 162))),
  (.mul .one (.atom (.input 127))), (.mul .one (.atom (.input 115))), (.mul .one (.atom (.input 118))),
  (.mul .one (.mul .one (.atom (.input 164)))), (.mul .one (.atom (.input 136))), (.mul .one (.atom (.input 166))),
  (.mul .one (.atom (.input 119))), (.sub (.arg (.name .B)) (.arg (.name .b))), (.mul .one (.atom (.input 125))),
  (.mul .one (.atom (.input 126))), (.mul .one (.atom (.input 132))), (.mul .one (.mul .one (.atom (.input 134)))),
  (.mul .one (.mul .one (.atom (.input 144))))]
def w3 : List Step := [
  (.mul .one (.atom (.input 145))), (.mul .one (.atom (.input 185))), (.add (.mul (.arg (.prob .all .here 0)) .one) .zero),
  (.mul .one (.mul .one (.atom (.input 528)))), (.mul .one (.mul .one (.atom (.input 469)))), (.mul .one (.mul .one (.atom (.input 574)))),
  (.mul .one (.mul .one (.atom (.input 226)))), (.mul .one (.mul .one (.atom (.input 470)))), (.mul .one (.mul .one (.atom (.input 575)))),
  (.mul .one (.mul .one (.atom (.input 6)))), (.mul .one (.mul .one (.atom (.input 576)))), (.mul .one (.mul .one (.atom (.input 15)))),
  (.mul .one (.mul .one (.atom (.input 28)))), (.mul .one (.mul .one (.atom (.input 577)))), (.mul .one (.atom (.input 48))),
  (.mul .one (.atom (.input 107))), (.mul (.arg (.name .rho)) (.arg (.name .b))), (.mul .one (.atom (.input 242))),
  (.mul .one (.mul .one (.atom (.input 527)))), (.mul .one (.mul .one (.atom (.input 467)))), (.mul .one (.mul .one (.atom (.input 570)))),
  (.mul .one (.mul .one (.atom (.input 224)))), (.mul .one (.mul .one (.atom (.input 468)))), (.mul .one (.mul .one (.atom (.input 571)))),
  (.mul .one (.mul .one (.atom (.input 187)))), (.mul .one (.mul .one (.atom (.input 572)))), (.mul .one (.mul .one (.atom (.input 189)))),
  (.mul .one (.mul .one (.atom (.input 199)))), (.mul .one (.mul .one (.atom (.input 573)))), (.mul .one (.mul .one (.atom (.input 50)))),
  (.mul .one (.mul .one (.atom (.input 533)))), (.mul .one (.mul .one (.atom (.input 524)))), (.mul .one (.mul .one (.atom (.input 545)))),
  (.mul .one (.mul .one (.atom (.input 460)))), (.mul .one (.mul .one (.atom (.input 525)))), (.mul .one (.mul .one (.atom (.input 548)))),
  (.mul .one (.mul .one (.atom (.input 459)))), (.mul .one (.mul .one (.atom (.input 546)))), (.mul .one (.mul .one (.atom (.input 462)))),
  (.mul .one (.mul .one (.atom (.input 526)))), (.mul .one (.mul .one (.atom (.input 562)))), (.mul .one (.mul .one (.atom (.input 547)))),
  (.mul .one (.mul .one (.atom (.input 461)))), (.mul .one (.mul .one (.atom (.input 465)))), (.mul .one (.mul .one (.atom (.input 561)))),
  (.mul .one (.mul .one (.atom (.input 549)))), (.mul .one (.mul .one (.atom (.input 552)))), (.mul .one (.mul .one (.atom (.input 463)))),
  (.mul .one (.mul .one (.atom (.input 550)))), (.mul .one (.mul .one (.atom (.input 563)))), (.mul .one (.mul .one (.atom (.input 560)))),
  (.mul .one (.mul .one (.atom (.input 553)))), (.mul .one (.mul .one (.atom (.input 464)))), (.mul .one (.mul .one (.atom (.input 466)))),
  (.mul .one (.mul .one (.atom (.input 564)))), (.mul .one (.mul .one (.atom (.input 551)))), (.mul .one (.mul .one (.atom (.input 554)))),
  (.mul .one (.mul .one (.atom (.input 557)))), (.mul .one (.mul .one (.atom (.input 565)))), (.mul .one (.mul .one (.atom (.input 559)))),
  (.mul .one (.mul .one (.atom (.input 556)))), (.mul .one (.mul .one (.atom (.input 555)))), (.mul .one (.mul .one (.atom (.input 558)))),
  (.mul .one (.mul .one (.atom (.input 567))))]
def w4 : List Step := [
  (.mul .one (.mul .one (.atom (.input 566)))), (.mul .one (.mul .one (.atom (.input 568)))), (.mul .one (.mul .one (.atom (.input 569)))),
  (.mul .one (.mul .one (.atom (.input 114)))), (.mul .one (.mul .one (.atom (.input 111)))), (.mul .one (.mul .one (.atom (.input 108)))),
  (.mul .one (.mul .one (.atom (.input 593)))), (.mul .one (.mul .one (.atom (.input 578)))), (.mul .one (.mul .one (.atom (.input 598)))),
  (.mul .one (.mul .one (.atom (.input 181)))), (.mul .one (.mul .one (.atom (.input 579)))), (.mul .one (.mul .one (.atom (.input 599)))),
  (.mul .one (.mul .one (.atom (.input 177)))), (.mul .one (.mul .one (.atom (.input 600)))), (.mul .one (.mul .one (.atom (.input 218)))),
  (.mul .one (.mul .one (.atom (.input 580)))), (.mul .one (.mul .one (.atom (.input 601)))), (.mul .one (.mul .one (.atom (.input 592)))),
  (.mul .one (.mul .one (.atom (.input 22)))), (.mul .one (.mul .one (.atom (.input 594)))), (.mul .one (.mul .one (.atom (.input 9)))),
  (.mul .one (.mul .one (.atom (.input 36)))), (.mul .one (.mul .one (.atom (.input 595)))), (.mul .one (.mul .one (.atom (.input 2)))),
  (.mul .one (.mul .one (.atom (.input 596)))), (.mul .one (.mul .one (.atom (.input 17)))), (.mul .one (.mul .one (.atom (.input 30)))),
  (.mul .one (.mul .one (.atom (.input 597)))), (.mul .one (.atom (.input 401))), (.mul .one (.atom (.input 350))),
  (.mul .one (.atom (.input 413))), (.mul .one (.atom (.input 247))), (.mul .one (.atom (.input 360))),
  (.mul .one (.atom (.input 412))), (.mul .one (.atom (.input 244))), (.mul .one (.atom (.input 430))),
  (.mul .one (.atom (.input 254))), (.mul .one (.atom (.input 359))), (.mul .one (.atom (.input 410))),
  (.mul .one (.atom (.input 367))), (.mul .one (.atom (.input 429))), (.mul .one (.atom (.input 246))),
  (.mul .one (.atom (.input 252))), (.mul .one (.atom (.input 357))), (.mul .one (.atom (.input 435))),
  (.mul .one (.atom (.input 261))), (.mul .one (.atom (.input 366))), (.mul .one (.atom (.input 427))),
  (.mul .one (.atom (.input 443))), (.mul .one (.atom (.input 250))), (.mul .one (.atom (.input 438))),
  (.mul .one (.atom (.input 434))), (.mul .one (.atom (.input 256))), (.mul .one (.atom (.input 259))),
  (.mul .one (.atom (.input 364))), (.mul .one (.atom (.input 370))), (.mul .one (.atom (.input 441))),
  (.mul .one (.atom (.input 448))), (.mul .one (.atom (.input 263))), (.mul .one (.atom (.input 437))),
  (.mul .one (.atom (.input 432))), (.mul .one (.atom (.input 445))), (.mul .one (.atom (.input 257))),
  (.mul .one (.atom (.input 368)))]
def w5 : List Step := [
  (.mul .one (.atom (.input 449))), (.mul .one (.mul .one (.atom (.input 112)))), (.mul .one (.mul .one (.atom (.input 109)))),
  (.mul .one (.mul .one (.atom (.input 49)))), (.mul .one (.mul .one (.atom (.input 113)))), (.mul .one (.mul .one (.atom (.input 110)))),
  (.mul .one (.mul .one (.atom (.input 51)))), (.neg .one), (.mul .one (.mul .one (.atom (.input 7)))),
  (.mul .one (.mul .one (.atom (.input 16)))), (.mul .one (.mul .one (.atom (.input 29)))), (.mul .one (.mul .one (.atom (.input 372)))),
  (.mul .one (.mul .one (.atom (.input 265)))), (.mul .one (.mul .one (.atom (.input 455)))), (.mul .one (.mul .one (.atom (.input 227)))),
  (.mul .one (.mul .one (.atom (.input 266)))), (.mul .one (.mul .one (.atom (.input 456)))), (.mul .one (.mul .one (.atom (.input 457)))),
  (.mul .one (.mul .one (.atom (.input 458)))), (.mul .one (.mul .one (.atom (.input 371)))), (.mul .one (.mul .one (.atom (.input 21)))),
  (.mul .one (.mul .one (.atom (.input 451)))), (.mul .one (.mul .one (.atom (.input 8)))), (.mul .one (.mul .one (.atom (.input 40)))),
  (.mul .one (.mul .one (.atom (.input 452)))), (.mul .one (.mul .one (.atom (.input 1)))), (.mul .one (.mul .one (.atom (.input 453)))),
  (.mul .one (.mul .one (.atom (.input 43)))), (.mul .one (.mul .one (.atom (.input 44)))), (.mul .one (.mul .one (.atom (.input 454)))),
  (.sub (.arg (.name .m)) .one), (.pow (.arg (.name .B)) 2), (.div .one (.arg (.name .m))),
  (.pow (.arg (.name .b)) 2), (.mul (.arg (.name .Cu)) (.arg (.name .Cu))), (.mul (.arg (.name .Ju)) (.arg (.name .Ju))),
  (.mul (.mul (.nat 2) (.arg (.name .Ju))) (.arg (.name .Cu))), (.sub (.arg (.name .Cu)) (.arg (.name .Ju))), (.div (.add (.atom (.input 47)) (.atom (.input 47))) (.nat 2)),
  (.sub (.arg (.name .hi)) (.arg (.name .lo))), (.mul (.arg (.name .lo)) (.arg (.name .hi))), (.sub (.atom (.input 178)) (.atom (.input 117))),
  (.sub (.atom (.input 182)) (.atom (.input 122))), (.sub (.atom (.input 184)) (.atom (.input 123))), (.sub (.atom (.input 20)) (.atom (.input 129))),
  (.sub (.atom (.input 39)) (.atom (.input 130))), (.sub (.atom (.input 188)) (.atom (.input 131))), (.sub (.atom (.input 35)) (.atom (.input 140))),
  (.sub (.atom (.input 192)) (.atom (.input 141))), (.sub (.atom (.input 195)) (.atom (.input 142))), (.sub (.atom (.input 196)) (.atom (.input 143))),
  (.sub (.atom (.input 201)) (.atom (.input 149))), (.sub (.atom (.input 204)) (.atom (.input 150))), (.sub (.atom (.input 208)) (.atom (.input 151))),
  (.sub (.atom (.input 209)) (.atom (.input 152))), (.sub (.atom (.input 214)) (.atom (.input 153))), (.sub (.atom (.input 219)) (.atom (.input 155))),
  (.sub (.atom (.input 220)) (.atom (.input 156))), (.sub (.atom (.input 42)) (.atom (.input 157))), (.sub (.atom (.input 221)) (.atom (.input 158))),
  (.sub (.atom (.input 222)) (.atom (.input 159))), (.sub (.atom (.input 223)) (.atom (.input 160))), (.sub (.atom (.input 228)) (.atom (.input 169))),
  (.sub (.atom (.input 230)) (.atom (.input 170)))]
def w6 : List Step := [
  (.sub (.atom (.input 232)) (.atom (.input 171))), (.sub (.atom (.input 233)) (.atom (.input 172))), (.sub (.atom (.input 236)) (.atom (.input 173))),
  (.sub (.atom (.input 240)) (.atom (.input 174))), (.sub (.atom (.input 241)) (.atom (.input 175))), (.mul .one .one),
  (.mul (.atom (.input 46)) .one), (.mul .one (.atom (.input 46))), (.mul (.atom (.input 46)) (.atom (.input 46))),
  (.mul (.atom (.input 4)) .one), (.mul .one (.atom (.input 4))), (.mul (.atom (.input 4)) (.atom (.input 46))),
  (.mul (.atom (.input 46)) (.atom (.input 4))), (.mul (.atom (.input 4)) (.atom (.input 4))), (.mul (.atom (.input 13)) .one),
  (.mul .one (.atom (.input 13))), (.mul (.atom (.input 13)) (.atom (.input 46))), (.mul (.atom (.input 46)) (.atom (.input 13))),
  (.mul (.atom (.input 13)) (.atom (.input 4))), (.mul (.atom (.input 4)) (.atom (.input 13))), (.mul (.atom (.input 13)) (.atom (.input 13))),
  (.mul (.atom (.input 26)) .one), (.mul .one (.atom (.input 26))), (.mul (.atom (.input 26)) (.atom (.input 46))),
  (.mul (.atom (.input 46)) (.atom (.input 26))), (.mul (.atom (.input 26)) (.atom (.input 4))), (.mul (.atom (.input 4)) (.atom (.input 26))),
  (.mul (.atom (.input 26)) (.atom (.input 13))), (.mul (.atom (.input 13)) (.atom (.input 26))), (.mul (.atom (.input 26)) (.atom (.input 26))),
  (.div .one (.arg (.name .b))), (.div (.add (.atom (.input 4)) (.atom (.input 4))) (.nat 2)), (.div (.add (.atom (.input 13)) (.atom (.input 13))) (.nat 2)),
  (.div (.add (.atom (.input 26)) (.atom (.input 26))) (.nat 2)), (.div (.add (.atom (.input 54)) (.atom (.input 54))) (.nat 2)), (.div (.add (.atom (.input 56)) (.atom (.input 56))) (.nat 2)),
  (.mul (.atom (.input 4)) (.atom (.input 54))), (.pow (.atom (.input 46)) 2), (.pow (.atom (.input 4)) 2),
  (.sub (.atom (.input 46)) (.arg (.name .eLo))), (.sub (.arg (.name .eHi)) (.atom (.input 46))), (.sub (.atom (.input 4)) (.arg (.name .vLo))),
  (.sub (.arg (.name .vHi)) (.atom (.input 4))), (.sub (.atom (.input 603)) (.atom (.input 604))), (.sub (.arg (.name .Cu)) (.atom (.input 603))),
  (.sub (.arg (.name .Cu)) (.atom (.input 604))), (.sub .one (.atom (.input 613))), (.sub .one (.arg (.name .Bt))),
  (.sub .one (.arg (.name .E))), (.mul (.arg (.name .E)) (.atom (.input 613))), (.mul (.arg (.name .T1)) (.atom (.input 615))),
  (.sub (.atom (.input 612)) (.atom (.input 613))), (.sub (.atom (.input 615)) (.atom (.input 614))), (.sub (.atom (.input 612)) (.arg (.name .baseRate))),
  (.pow (.arg (.name .dm)) 1), (.pow (.arg (.name .fm)) 1), (.sub .one (.arg (.name .fk))),
  (.div (.sub .one (.arg (.name .bt))) (.arg (.name .bt))), (.mul (.arg (.name .m)) (.sub .one (.arg (.name .newUpper)))), (.mul (.arg (.name .m)) (.sub .one (.arg (.name .newLower)))),
  (.sub .one (.arg (.name .dk))), (.neg (.arg (.name .Ju))), (.pow (.arg (.name .Cu)) 2),
  (.div (.add (.atom (.input 608)) (.atom (.input 608))) (.nat 2))]
def w7 : List Step := [
  (.div (.add (.atom (.input 695)) (.atom (.input 695))) (.nat 2)), (.div (.add (.atom (.input 710)) (.atom (.input 710))) (.nat 2)), (.sub (.mul (.arg (.name .Cu)) (.atom (.input 602))) (.atom (.input 608))),
  (.sub (.mul (.arg (.name .Cu)) (.atom (.input 608))) (.atom (.input 695))), (.sub (.mul (.arg (.name .Cu)) (.atom (.input 695))) (.atom (.input 710))), (.sub (.mul (.arg (.name .Cu)) (.atom (.input 710))) (.atom (.input 728))),
  (.sub (.atom (.input 54)) (.atom (.input 728))), (.sub (.atom (.input 56)) (.atom (.input 729))), (.pow (.arg (.name .dm)) 2),
  (.pow (.arg (.name .fm)) 2), (.div (.sub (.arg (.name .D)) (.arg (.name .Dm))) (.arg (.name .rho))), (.mul (.atom (.input 608)) .one),
  (.mul .one (.atom (.input 608))), (.mul (.atom (.input 608)) (.atom (.input 46))), (.mul (.atom (.input 46)) (.atom (.input 608))),
  (.mul (.atom (.input 608)) (.atom (.input 4))), (.mul (.atom (.input 4)) (.atom (.input 608))), (.mul (.atom (.input 608)) (.atom (.input 608))),
  (.mul (.atom (.input 612)) .one), (.mul .one (.atom (.input 612))), (.mul (.atom (.input 612)) (.atom (.input 46))),
  (.mul (.atom (.input 46)) (.atom (.input 612))), (.mul (.atom (.input 612)) (.atom (.input 4))), (.mul (.atom (.input 4)) (.atom (.input 612))),
  (.mul (.atom (.input 612)) (.atom (.input 608))), (.mul (.atom (.input 608)) (.atom (.input 612))), (.mul (.atom (.input 612)) (.atom (.input 612))),
  (.mul (.atom (.input 613)) .one), (.mul (.atom (.input 613)) (.atom (.input 46))), (.mul (.atom (.input 46)) (.atom (.input 613))),
  (.mul (.atom (.input 613)) (.atom (.input 4))), (.mul (.atom (.input 4)) (.atom (.input 613))), (.mul (.atom (.input 613)) (.atom (.input 608))),
  (.mul (.atom (.input 608)) (.atom (.input 613))), (.mul (.atom (.input 613)) (.atom (.input 612))), (.mul (.atom (.input 612)) (.atom (.input 613))),
  (.mul (.atom (.input 613)) (.atom (.input 613))), (.div (.add (.mul (.atom (.input 13)) (.atom (.input 608))) (.mul (.atom (.input 608)) (.atom (.input 13)))) (.nat 2)), (.div (.add (.mul (.atom (.input 695)) .one) (.mul .one (.atom (.input 695)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 695)) (.atom (.input 4))) (.mul (.atom (.input 4)) (.atom (.input 695)))) (.nat 2)), (.div (.add (.mul (.atom (.input 695)) (.atom (.input 608))) (.mul (.atom (.input 608)) (.atom (.input 695)))) (.nat 2)), (.div (.add (.mul (.atom (.input 695)) (.atom (.input 46))) (.mul (.atom (.input 46)) (.atom (.input 695)))) (.nat 2)),
  (.mul (.atom (.input 695)) (.atom (.input 13))), (.mul (.atom (.input 13)) (.atom (.input 695))), (.mul (.atom (.input 695)) (.atom (.input 695))),
  (.mul (.atom (.input 710)) (.atom (.input 710))), (.mul (.atom (.input 612)) (.atom (.input 13))), (.mul (.atom (.input 13)) (.atom (.input 612))),
  (.mul (.atom (.input 612)) (.atom (.input 695))), (.mul (.atom (.input 695)) (.atom (.input 612))), (.mul (.atom (.input 613)) (.atom (.input 13))),
  (.mul (.atom (.input 13)) (.atom (.input 613))), (.mul (.atom (.input 613)) (.atom (.input 695))), (.mul (.atom (.input 695)) (.atom (.input 613))),
  (.mul (.atom (.input 604)) .one), (.mul .one (.atom (.input 604))), (.mul (.atom (.input 604)) (.atom (.input 46))),
  (.mul (.atom (.input 46)) (.atom (.input 604))), (.mul (.atom (.input 604)) (.atom (.input 4))), (.mul (.atom (.input 4)) (.atom (.input 604))),
  (.mul (.atom (.input 604)) (.atom (.input 604))), (.mul (.atom (.input 612)) (.atom (.input 604))), (.mul (.atom (.input 604)) (.atom (.input 612))),
  (.mul (.atom (.input 613)) (.atom (.input 604)))]

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeDefs00

/- Erdos1020General/TapeDefs01.lean -/
section FileTapeDefs01
/-! Shared arithmetic expressions in dependency order. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

def w8 : List Step := [
  (.mul (.atom (.input 604)) (.atom (.input 613))), (.mul (.atom (.input 603)) (.atom (.input 603)))]
def w9 : List Step := [
  (.mul .one (.atom (.ref 8 0))), (.mul .one (.atom (.ref 8 1))), (.mul .one (.atom (.ref 8 2))),
  (.mul .one (.atom (.ref 8 3))), (.mul .one (.atom (.ref 8 4))), (.mul .one (.atom (.ref 8 5))),
  (.mul .one (.atom (.ref 8 6))), (.mul .one (.atom (.ref 8 7))), (.mul .one (.atom (.ref 8 8))),
  (.mul .one (.atom (.ref 8 9))), (.mul .one (.atom (.ref 8 10))), (.mul .one (.atom (.ref 8 11))),
  (.mul .one (.atom (.ref 8 12))), (.mul .one (.atom (.ref 8 13))), (.mul .one (.atom (.ref 8 14))),
  (.mul .one (.atom (.ref 8 15))), (.mul .one (.mul .one (.atom (.ref 8 16)))), (.mul .one (.atom (.ref 8 17))),
  (.mul .one (.atom (.ref 8 18))), (.mul .one (.atom (.ref 8 19))), (.mul .one (.atom (.ref 8 20))),
  (.mul .one (.atom (.ref 8 21))), (.mul .one (.atom (.ref 8 22))), (.mul .one (.atom (.ref 8 23))),
  (.mul .one (.atom (.ref 8 24))), (.mul .one (.atom (.ref 8 25))), (.mul .one (.atom (.ref 8 26))),
  (.mul .one (.atom (.ref 8 27))), (.mul .one (.atom (.ref 8 28))), (.mul .one (.atom (.ref 8 30))),
  (.mul .one (.atom (.ref 8 31))), (.mul .one (.atom (.ref 8 32))), (.mul .one (.atom (.ref 8 33))),
  (.mul .one (.atom (.ref 8 34))), (.mul .one (.atom (.ref 8 35))), (.mul .one (.atom (.ref 8 36))),
  (.mul .one (.atom (.ref 8 37))), (.mul .one (.atom (.ref 8 38))), (.mul .one (.atom (.ref 8 39))),
  (.mul .one (.atom (.ref 8 40))), (.mul .one (.atom (.ref 8 42))), (.mul .one (.atom (.ref 8 44))),
  (.mul .one (.atom (.ref 8 46))), (.mul .one (.atom (.ref 8 48))), (.mul .one (.atom (.ref 8 49))),
  (.mul .one (.atom (.ref 8 50))), (.mul .one (.atom (.ref 8 54))), (.mul .one (.atom (.ref 8 56))),
  (.mul .one (.atom (.ref 8 58))), (.mul .one (.atom (.ref 8 59))), (.div (.mul (.arg (.name .r)) (.atom (.ref 8 61))) (.mul (.arg (.name .N)) (.sub (.arg (.name .N)) .one))),
  (.mul .one (.atom (.ref 7 2))), (.mul .one (.atom (.ref 7 3))), (.mul .one (.atom (.ref 7 4))),
  (.mul .one (.atom (.ref 7 5))), (.mul .one (.atom (.ref 7 6))), (.mul .one (.atom (.ref 7 7))),
  (.mul .one (.atom (.ref 7 8))), (.mul .one (.atom (.ref 7 9))), (.mul .one (.atom (.ref 7 10))),
  (.mul .one (.atom (.ref 7 12))), (.mul .one (.atom (.ref 7 13))), (.mul .one (.atom (.ref 7 14))),
  (.mul .one (.atom (.ref 7 15)))]
def w10 : List Step := [
  (.mul .one (.atom (.ref 8 16))), (.mul .one (.atom (.ref 8 17))), (.mul .one (.atom (.ref 8 18))),
  (.mul .one (.atom (.ref 8 19))), (.mul .one (.atom (.ref 8 22))), (.mul .one (.atom (.ref 8 23))),
  (.mul .one (.atom (.ref 8 24))), (.mul .one (.atom (.ref 8 25))), (.mul .one (.atom (.ref 8 26))),
  (.mul .one (.atom (.ref 8 27))), (.mul .one (.atom (.ref 8 28))), (.mul .one (.atom (.ref 8 29))),
  (.mul .one (.atom (.ref 8 30))), (.mul .one (.atom (.ref 8 31))), (.mul .one (.atom (.ref 8 32))),
  (.mul .one (.atom (.ref 8 33))), (.mul .one (.atom (.ref 8 34))), (.mul .one (.atom (.ref 8 35))),
  (.mul .one (.atom (.ref 8 36))), (.mul .one (.atom (.ref 8 37))), (.mul .one (.atom (.ref 8 38))),
  (.mul .one (.atom (.ref 8 39))), (.mul .one (.atom (.ref 8 40))), (.mul .one (.atom (.ref 8 41))),
  (.mul .one (.atom (.ref 8 44))), (.mul .one (.atom (.ref 8 45))), (.mul .one (.atom (.ref 8 46))),
  (.mul .one (.atom (.ref 8 48))), (.mul .one (.atom (.ref 8 50))), (.mul .one (.atom (.ref 8 51))),
  (.mul .one (.atom (.ref 8 52))), (.mul .one (.atom (.ref 8 53))), (.mul .one (.atom (.ref 8 54))),
  (.mul .one (.atom (.ref 8 55))), (.mul .one (.atom (.ref 8 56))), (.mul .one (.atom (.ref 8 59))),
  (.mul .one (.atom (.ref 8 60))), (.mul .one (.atom (.ref 8 61))), (.mul .one (.atom (.ref 8 62))),
  (.mul .one (.atom (.ref 8 63))), (.mul .one (.atom (.ref 7 0))), (.mul .one (.atom (.ref 7 1))),
  (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1679)))) (.atom (.ref 8 2)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1676)))) (.atom (.ref 8 3)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1678)))) (.atom (.ref 8 4)))),
  (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1668)))) (.atom (.ref 8 5)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1666)))) (.atom (.ref 8 6)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1663)))) (.atom (.ref 8 7)))),
  (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1665)))) (.atom (.ref 8 8)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1655)))) (.atom (.ref 8 9)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1681)))) (.atom (.ref 8 22)))),
  (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1680)))) (.atom (.ref 8 23)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1667)))) (.atom (.ref 8 24)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1706)))) (.atom (.ref 8 25)))),
  (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1703)))) (.atom (.ref 8 26)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1705)))) (.atom (.ref 8 27)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1695)))) (.atom (.ref 8 28)))),
  (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1693)))) (.atom (.ref 8 29)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1690)))) (.atom (.ref 8 30)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1692)))) (.atom (.ref 8 31)))),
  (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1682)))) (.atom (.ref 8 32)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1708)))) (.atom (.ref 8 44)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1707)))) (.atom (.ref 8 45)))),
  (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1694)))) (.atom (.ref 8 46))))]
def w11 : List Step := [
  (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1712)))) (.atom (.ref 9 48)))), (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1711)))) (.atom (.ref 9 50)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1202)))) (.atom (.ref 10 0))) (.atom (.ref 8 7)))),
  (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1196)))) (.atom (.ref 10 1))) (.atom (.ref 8 8)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1200)))) (.atom (.ref 10 2))) (.atom (.ref 8 9)))), (.mul .one (.sub (.sub (.atom (.ref 8 2)) (.atom (.ref 10 3))) (.atom (.ref 8 10)))),
  (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1177)))) (.atom (.ref 10 4))) (.atom (.ref 8 11)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1171)))) (.atom (.ref 10 5))) (.atom (.ref 8 12)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1175)))) (.atom (.ref 10 6))) (.atom (.ref 8 13)))),
  (.mul .one (.sub (.sub (.atom (.ref 8 3)) (.atom (.ref 10 7))) (.atom (.ref 8 14)))), (.mul (.atom (.ref 8 15)) (.sub (.arg (.name .r)) .one)), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1206)))) (.atom (.ref 10 17))) (.atom (.ref 8 16)))),
  (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1204)))) (.atom (.ref 10 18))) (.atom (.ref 8 17)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1179)))) (.atom (.ref 10 19))) (.atom (.ref 8 18)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1350)))) (.atom (.ref 10 20))) (.atom (.ref 8 19)))),
  (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1344)))) (.atom (.ref 10 21))) (.atom (.ref 8 20)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1348)))) (.atom (.ref 10 22))) (.atom (.ref 8 21)))), (.mul .one (.sub (.sub (.atom (.ref 8 4)) (.atom (.ref 10 23))) (.atom (.ref 8 22)))),
  (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1325)))) (.atom (.ref 10 24))) (.atom (.ref 8 23)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1319)))) (.atom (.ref 10 25))) (.atom (.ref 8 24)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1323)))) (.atom (.ref 10 26))) (.atom (.ref 8 25)))),
  (.mul .one (.sub (.sub (.atom (.ref 8 5)) (.atom (.ref 10 27))) (.atom (.ref 8 26)))), (.sub .one (.atom (.ref 8 27))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1354)))) (.atom (.ref 10 38))) (.atom (.ref 8 28)))),
  (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1352)))) (.atom (.ref 10 39))) (.atom (.ref 8 29)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1327)))) (.atom (.ref 10 40))) (.atom (.ref 8 30)))), (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1382)))) (.atom (.ref 10 42))) (.atom (.ref 8 32)))),
  (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1380)))) (.atom (.ref 10 44))) (.atom (.ref 8 34)))), (.mul .one (.atom (.ref 8 7))), (.mul .one (.atom (.ref 8 8))),
  (.mul .one (.atom (.ref 8 9))), (.mul .one (.atom (.ref 8 10))), (.mul .one (.atom (.ref 8 11))),
  (.mul .one (.atom (.ref 8 12))), (.mul .one (.atom (.ref 8 13))), (.mul .one (.atom (.ref 8 14))),
  (.mul .one (.atom (.ref 8 16))), (.mul .one (.atom (.ref 8 17))), (.mul .one (.atom (.ref 8 18))),
  (.mul .one (.atom (.ref 8 19))), (.mul .one (.atom (.ref 8 20))), (.mul .one (.atom (.ref 8 21))),
  (.mul .one (.atom (.ref 8 22))), (.mul .one (.atom (.ref 8 23))), (.mul .one (.atom (.ref 8 24))),
  (.mul .one (.atom (.ref 8 25))), (.mul .one (.atom (.ref 8 26))), (.mul .one (.atom (.ref 8 28))),
  (.mul .one (.atom (.ref 8 29))), (.mul .one (.atom (.ref 8 30))), (.mul .one (.atom (.ref 8 32))),
  (.mul .one (.atom (.ref 8 34))), (.mul .one (.atom (.ref 8 37))), (.mul .one (.atom (.ref 8 38))),
  (.mul .one (.atom (.ref 8 39))), (.mul .one (.atom (.ref 8 40))), (.mul .one (.atom (.ref 8 41))),
  (.mul (.atom (.ref 8 42)) (.atom (.ref 8 43))), (.mul .one (.atom (.ref 8 49))), (.mul .one (.atom (.ref 8 50))),
  (.add (.atom (.ref 8 48)) (.mul (.atom (.ref 8 58)) (.atom (.ref 8 43)))), (.add (.atom (.ref 8 42)) (.mul (.arg (.name .b)) (.atom (.input 46)))), (.mul .one (.atom (.ref 8 45))),
  (.mul .one (.atom (.ref 8 44)))]
def w12 : List Step := [
  (.mul .one (.atom (.ref 9 46))), (.mul .one (.atom (.ref 9 52))), (.mul .one (.atom (.ref 9 47))),
  (.mul .one (.atom (.ref 9 53))), (.mul .one (.atom (.ref 9 57))), (.mul .one (.atom (.ref 9 59))),
  (.mul .one (.atom (.ref 9 60))), (.mul .one (.atom (.ref 9 61))), (.add (.mul (.arg (.prob .off .here 0)) (.atom (.ref 8 2))) .zero),
  (.div (.mul (.neg (.atom (.ref 9 58))) (.atom (.ref 9 43))) (.atom (.ref 8 16))), (.mul (.atom (.ref 9 48)) (.atom (.ref 9 60))), (.mul (.atom (.ref 9 48)) (.atom (.ref 9 59))),
  (.mul (.atom (.ref 9 48)) (.atom (.ref 9 50))), (.mul .one (.atom (.ref 8 17))), (.mul .one (.atom (.ref 7 3))),
  (.mul .one (.atom (.ref 7 4))), (.mul .one (.atom (.ref 7 5))), (.mul .one (.atom (.ref 7 9))),
  (.mul .one (.atom (.ref 7 12))), (.mul .one (.atom (.ref 7 14))), (.mul .one (.atom (.ref 8 15))),
  (.mul .one (.atom (.ref 7 18))), (.mul .one (.atom (.ref 7 20))), (.mul .one (.atom (.ref 7 21))),
  (.mul .one (.atom (.ref 7 23))), (.mul .one (.atom (.ref 7 25))), (.mul .one (.atom (.ref 7 26))),
  (.mul .one (.atom (.ref 8 14))), (.mul .one (.atom (.ref 8 1))), (.mul .one (.atom (.ref 7 28))),
  (.mul .one (.atom (.ref 7 29))), (.mul .one (.atom (.ref 7 30))), (.mul .one (.atom (.ref 7 31))),
  (.mul .one (.atom (.ref 7 32))), (.mul .one (.atom (.ref 7 33))), (.mul .one (.atom (.ref 7 34))),
  (.mul .one (.atom (.ref 7 35))), (.mul .one (.atom (.ref 7 36))), (.mul .one (.atom (.ref 7 37))),
  (.mul .one (.atom (.ref 7 38))), (.mul .one (.atom (.ref 7 39))), (.mul .one (.atom (.ref 7 40))),
  (.mul .one (.atom (.ref 7 41))), (.mul .one (.atom (.ref 7 42))), (.mul .one (.atom (.ref 7 43))),
  (.mul .one (.atom (.ref 7 44))), (.mul .one (.atom (.ref 7 45))), (.mul .one (.atom (.ref 7 46))),
  (.mul .one (.atom (.ref 7 47))), (.mul .one (.atom (.ref 7 48))), (.mul .one (.atom (.ref 7 49))),
  (.mul .one (.atom (.ref 7 50))), (.mul .one (.atom (.ref 7 51))), (.mul .one (.atom (.ref 7 52))),
  (.mul .one (.atom (.ref 7 53))), (.mul .one (.atom (.ref 7 54))), (.mul .one (.atom (.ref 7 55))),
  (.mul .one (.atom (.ref 7 56))), (.mul .one (.atom (.ref 9 56))), (.mul .one (.atom (.ref 7 57))),
  (.mul .one (.atom (.ref 7 58))), (.mul .one (.atom (.ref 7 59))), (.mul .one (.atom (.ref 7 60))),
  (.mul .one (.atom (.ref 7 62)))]
def w13 : List Step := [
  (.mul .one (.atom (.ref 9 0))), (.mul .one (.atom (.ref 8 63))), (.mul .one (.atom (.ref 7 0))),
  (.mul .one (.atom (.ref 10 51))), (.mul .one (.atom (.ref 7 1))), (.mul .one (.atom (.ref 7 2))),
  (.mul .one (.atom (.ref 7 3))), (.mul .one (.add (.add (.atom (.ref 7 1)) (.atom (.ref 7 4))) (.atom (.ref 8 3)))), (.div (.pow (.atom (.ref 7 7)) 0) (.arg (.name .r))),
  (.div (.pow (.atom (.ref 7 7)) 1) (.arg (.name .r))), (.div (.pow (.atom (.ref 7 7)) 2) (.arg (.name .r))), (.div (.pow (.atom (.ref 7 7)) 3) (.arg (.name .r))),
  (.div (.pow (.atom (.ref 7 7)) 4) (.arg (.name .r))), (.mul .one (.add (.atom (.ref 7 4)) (.atom (.ref 8 3)))), (.mul .one (.add (.atom (.ref 7 5)) (.atom (.ref 8 4)))),
  (.mul .one (.add (.atom (.ref 7 6)) (.atom (.ref 8 5)))), (.add (.mul (.atom (.ref 10 48)) (.atom (.ref 9 9))) (.mul (.arg (.name .B)) (.atom (.ref 7 8)))), (.add (.mul (.atom (.ref 10 48)) (.atom (.ref 9 11))) (.mul (.arg (.name .B)) (.atom (.ref 7 9)))),
  (.add (.mul (.atom (.ref 10 48)) (.atom (.ref 9 12))) (.mul (.arg (.name .B)) (.atom (.ref 7 10)))), (.mul .one (.sub (.atom (.ref 9 6)) (.atom (.ref 7 14)))), (.mul .one (.sub (.atom (.ref 9 9)) (.atom (.ref 7 8)))),
  (.mul .one (.sub (.atom (.ref 9 11)) (.atom (.ref 7 9)))), (.mul .one (.sub (.atom (.ref 9 21)) (.atom (.ref 7 22)))), (.mul .one (.sub (.atom (.ref 9 24)) (.atom (.ref 7 25)))),
  (.mul .one (.sub (.atom (.ref 9 26)) (.atom (.ref 7 27)))), (.mul .one (.atom (.ref 7 4))), (.mul .one (.atom (.ref 7 5))),
  (.mul .one (.atom (.ref 7 6))), (.mul .one (.atom (.ref 7 14))), (.mul .one (.atom (.ref 7 8))),
  (.mul .one (.atom (.ref 7 9))), (.mul .one (.atom (.ref 7 20))), (.mul .one (.atom (.ref 7 22))),
  (.mul .one (.atom (.ref 7 23))), (.mul .one (.atom (.ref 7 25))), (.mul .one (.atom (.ref 7 27))),
  (.mul .one (.atom (.ref 7 28))), (.pow (.atom (.ref 10 48)) 2), (.mul (.mul (.nat 2) (.atom (.ref 10 48))) (.arg (.name .B))),
  (.sub .one (.mul (.atom (.ref 7 32)) (.atom (.ref 10 27)))), (.mul (.atom (.ref 7 33)) (.atom (.input 4))), (.sub (.atom (.ref 8 12)) (.atom (.input 116))),
  (.sub (.atom (.ref 8 9)) (.atom (.input 121))), (.sub (.atom (.ref 8 14)) (.atom (.input 154))), (.sub (.add (.mul (.atom (.ref 10 48)) (.atom (.ref 9 6))) (.mul (.arg (.name .B)) (.atom (.ref 7 14)))) (.atom (.input 168))),
  (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 12)))), (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 15)))), (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 10)))),
  (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 19)))), (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 11)))), (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 21)))),
  (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 24)))), (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 26)))), (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 29)))),
  (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 13)))), (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 16)))), (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 17)))),
  (.mul (.atom (.ref 6 5)) (.mul .one (.atom (.ref 7 18)))), (.mul (.atom (.ref 6 5)) (.mul .one (.sub (.atom (.ref 9 19)) (.atom (.ref 7 20))))), (.mul (.atom (.ref 6 5)) (.mul .one (.sub (.atom (.ref 9 22)) (.atom (.ref 7 23))))),
  (.mul (.atom (.ref 6 5)) (.mul .one (.sub (.atom (.ref 9 27)) (.atom (.ref 7 28))))), (.mul (.atom (.ref 6 5)) (.mul .one (.sub (.atom (.ref 9 4)) (.atom (.ref 7 12))))), (.mul (.atom (.ref 6 5)) (.mul .one (.sub (.atom (.ref 9 7)) (.atom (.ref 7 15))))),
  (.mul (.atom (.ref 6 5)) (.mul .one (.sub (.atom (.ref 9 12)) (.atom (.ref 7 10)))))]
def w14 : List Step := [
  (.mul (.atom (.ref 7 5)) (.mul .one (.sub (.atom (.ref 10 18)) (.atom (.ref 8 19))))), (.mul (.atom (.ref 7 5)) (.mul .one (.sub (.atom (.ref 10 3)) (.atom (.ref 8 11))))), (.mul (.atom (.ref 7 5)) (.mul .one (.sub (.atom (.ref 10 20)) (.atom (.ref 8 21))))),
  (.mul (.atom (.ref 7 5)) (.mul .one (.sub (.atom (.ref 10 23)) (.atom (.ref 8 24))))), (.mul (.atom (.ref 7 5)) (.mul .one (.sub (.atom (.ref 10 25)) (.atom (.ref 8 26))))), (.mul (.atom (.ref 7 5)) (.mul .one (.sub (.atom (.ref 10 28)) (.atom (.ref 8 29))))),
  (.mul (.atom (.ref 7 5)) (.mul .one (.sub (.atom (.ref 10 5)) (.atom (.ref 8 13))))), (.mul (.atom (.ref 7 5)) (.mul .one (.sub (.atom (.ref 10 8)) (.atom (.ref 8 16))))), (.mul (.atom (.ref 7 5)) (.mul .one (.sub (.atom (.ref 10 10)) (.atom (.ref 8 17))))),
  (.mul (.atom (.ref 7 5)) (.mul .one (.sub (.atom (.ref 10 13)) (.atom (.ref 8 18))))), (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 7)))), (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 10)))),
  (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 15)))), (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 17)))), (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 6)))),
  (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 19)))), (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 22)))), (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 24)))),
  (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 27)))), (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 8)))), (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 11)))),
  (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 13)))), (.mul (.atom (.ref 7 5)) (.mul .one (.atom (.ref 9 16)))), (.div (.arg (.name .N)) (.add (.atom (.ref 13 61)) .one)),
  (.mul (.atom (.ref 11 27)) .zero), (.mul (.atom (.ref 11 27)) (.atom (.input 4))), (.mul (.atom (.ref 11 27)) (.atom (.input 13))),
  (.mul (.atom (.ref 11 27)) (.atom (.input 26))), (.mul (.atom (.ref 11 27)) (.atom (.input 54))), (.mul (.atom (.ref 11 27)) (.atom (.input 56))),
  (.sub (.atom (.ref 7 26)) (.atom (.ref 7 20))), (.sub (.mul (.atom (.input 4)) (.atom (.input 56))) (.atom (.ref 7 29))), (.div (.add (.atom (.ref 7 5)) (.atom (.ref 7 5))) (.nat 2)),
  (.div (.add (.atom (.ref 7 6)) (.atom (.ref 7 7))) (.nat 2)), (.div (.add (.atom (.ref 7 8)) (.atom (.ref 7 8))) (.nat 2)), (.div (.add (.atom (.ref 7 9)) (.atom (.ref 7 10))) (.nat 2)),
  (.div (.add (.atom (.ref 7 11)) (.atom (.ref 7 12))) (.nat 2)), (.div (.add (.atom (.ref 7 13)) (.atom (.ref 7 13))) (.nat 2)), (.div (.add (.atom (.ref 7 14)) (.atom (.ref 7 15))) (.nat 2)),
  (.div (.add (.atom (.ref 7 16)) (.atom (.ref 7 17))) (.nat 2)), (.div (.add (.atom (.ref 7 18)) (.atom (.ref 7 19))) (.nat 2)), (.div (.add (.atom (.ref 7 20)) (.atom (.ref 7 20))) (.nat 2)),
  (.div (.add (.atom (.ref 7 21)) (.atom (.ref 7 22))) (.nat 2)), (.div (.add (.atom (.ref 7 23)) (.atom (.ref 7 24))) (.nat 2)), (.div (.add (.atom (.ref 7 25)) (.atom (.ref 7 26))) (.nat 2)),
  (.div (.add (.atom (.ref 7 27)) (.atom (.ref 7 28))) (.nat 2)), (.div (.add (.atom (.ref 7 29)) (.atom (.ref 7 29))) (.nat 2)), (.div (.add (.mul (.atom (.ref 7 37)) .one) (.mul .one (.atom (.ref 7 37)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 7 37)) (.atom (.input 46))) (.mul (.atom (.input 46)) (.atom (.ref 7 37)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 7 37)) (.atom (.input 4))) (.mul (.atom (.input 4)) (.atom (.ref 7 37)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 7 37)) (.atom (.input 13))) (.mul (.atom (.input 13)) (.atom (.ref 7 37)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 7 37)) (.atom (.input 26))) (.mul (.atom (.input 26)) (.atom (.ref 7 37)))) (.nat 2)), (.mul (.atom (.ref 7 37)) (.atom (.ref 7 37))), (.div (.add (.mul (.atom (.ref 7 12)) .one) (.mul .one (.atom (.ref 7 12)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 7 12)) (.atom (.input 46))) (.mul (.atom (.input 46)) (.atom (.ref 7 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 7 12)) (.atom (.input 4))) (.mul (.atom (.input 4)) (.atom (.ref 7 12)))) (.nat 2)), (.mul (.atom (.ref 7 12)) (.atom (.input 13))),
  (.mul (.atom (.input 13)) (.atom (.ref 7 12))), (.mul (.atom (.ref 7 12)) (.atom (.input 26))), (.mul (.atom (.input 26)) (.atom (.ref 7 12))),
  (.mul (.atom (.ref 7 12)) (.atom (.ref 7 37))), (.mul (.atom (.ref 7 37)) (.atom (.ref 7 12))), (.mul (.atom (.ref 7 12)) (.atom (.ref 7 12))),
  (.div (.add (.mul (.atom (.ref 7 38)) .one) (.mul .one (.atom (.ref 7 38)))) (.nat 2))]
def w15 : List Step := [
  (.div (.add (.mul (.atom (.ref 8 38)) (.atom (.input 46))) (.mul (.atom (.input 46)) (.atom (.ref 8 38)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 8 38)) (.atom (.input 4))) (.mul (.atom (.input 4)) (.atom (.ref 8 38)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 8 38)) (.atom (.input 13))) (.mul (.atom (.input 13)) (.atom (.ref 8 38)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 8 38)) (.atom (.input 26))) (.mul (.atom (.input 26)) (.atom (.ref 8 38)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 8 38)) (.atom (.ref 8 37))) (.mul (.atom (.ref 8 37)) (.atom (.ref 8 38)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 8 38)) (.atom (.ref 8 12))) (.mul (.atom (.ref 8 12)) (.atom (.ref 8 38)))) (.nat 2)),
  (.mul (.atom (.ref 8 38)) (.atom (.ref 8 38))), (.mul (.atom (.ref 8 39)) (.atom (.ref 8 5))), (.div (.add (.mul (.atom (.ref 8 39)) (.atom (.ref 8 6))) (.mul (.atom (.ref 8 39)) (.atom (.ref 8 7)))) (.nat 2)),
  (.mul (.atom (.ref 8 39)) (.atom (.ref 8 8))), (.div (.add (.mul (.atom (.ref 8 39)) (.atom (.ref 8 9))) (.mul (.atom (.ref 8 39)) (.atom (.ref 8 10)))) (.nat 2)), (.mul (.atom (.ref 8 39)) (.atom (.ref 8 11))),
  (.mul (.atom (.ref 8 39)) (.atom (.ref 8 12))), (.mul (.atom (.ref 8 39)) (.atom (.ref 8 13))), (.mul (.atom (.ref 8 40)) (.atom (.ref 8 5))),
  (.div (.add (.mul (.atom (.ref 8 40)) (.atom (.ref 8 6))) (.mul (.atom (.ref 8 40)) (.atom (.ref 8 7)))) (.nat 2)), (.mul (.atom (.ref 8 40)) (.atom (.ref 8 8))), (.div (.add (.mul (.atom (.ref 8 40)) (.atom (.ref 8 9))) (.mul (.atom (.ref 8 40)) (.atom (.ref 8 10)))) (.nat 2)),
  (.mul (.atom (.ref 8 40)) (.atom (.ref 8 11))), (.mul (.atom (.ref 8 40)) (.atom (.ref 8 12))), (.mul (.atom (.ref 8 40)) (.atom (.ref 8 13))),
  (.mul (.atom (.ref 8 40)) (.atom (.ref 8 39))), (.mul (.atom (.ref 8 41)) (.atom (.ref 8 5))), (.div (.add (.mul (.atom (.ref 8 41)) (.atom (.ref 8 6))) (.mul (.atom (.ref 8 41)) (.atom (.ref 8 7)))) (.nat 2)),
  (.mul (.atom (.ref 8 41)) (.atom (.ref 8 8))), (.div (.add (.mul (.atom (.ref 8 41)) (.atom (.ref 8 9))) (.mul (.atom (.ref 8 41)) (.atom (.ref 8 10)))) (.nat 2)), (.mul (.atom (.ref 8 41)) (.atom (.ref 8 11))),
  (.mul (.atom (.ref 8 41)) (.atom (.ref 8 12))), (.mul (.atom (.ref 8 41)) (.atom (.ref 8 13))), (.mul (.atom (.ref 8 42)) (.atom (.ref 8 5))),
  (.div (.add (.mul (.atom (.ref 8 42)) (.atom (.ref 8 6))) (.mul (.atom (.ref 8 42)) (.atom (.ref 8 7)))) (.nat 2)), (.mul (.atom (.ref 8 42)) (.atom (.ref 8 8))), (.div (.add (.mul (.atom (.ref 8 42)) (.atom (.ref 8 9))) (.mul (.atom (.ref 8 42)) (.atom (.ref 8 10)))) (.nat 2)),
  (.mul (.atom (.ref 8 42)) (.atom (.ref 8 11))), (.mul (.atom (.ref 8 42)) (.atom (.ref 8 12))), (.mul (.atom (.ref 8 42)) (.atom (.ref 8 13))),
  (.mul (.atom (.ref 8 42)) (.atom (.ref 8 41))), (.add (.mul (.atom (.ref 8 47)) (.atom (.input 612))) (.mul (.arg (.name .Bt)) (.atom (.input 613)))), (.div (.atom (.ref 12 48)) (.atom (.ref 12 42))),
  (.mul (.atom (.ref 8 48)) (.atom (.input 612))), (.mul (.atom (.ref 12 42)) (.sub (.atom (.input 46)) (.arg (.name .eStar)))), (.mul (.div (.atom (.ref 12 42)) (.arg (.name .b))) (.arg (.name .E))),
  (.sub (.div (.arg (.name .highRate)) (.atom (.ref 8 47))) (.atom (.input 612))), (.sub (.atom (.ref 14 16)) (.atom (.input 616))), (.sub (.atom (.ref 8 46)) (.atom (.input 617))),
  (.mul (.atom (.ref 9 30)) .zero), (.sub (.arg (.name .Bt)) (.mul (.add .one (.div (.atom (.ref 9 32)) (.nat 2))) (.atom (.input 651)))), (.div (.arg (.name .E)) (.mul (.atom (.ref 12 15)) (.arg (.name .b)))),
  (.sub .one (.mul (.mul (.arg (.name .B)) (.atom (.ref 9 32))) (.atom (.ref 12 27)))), (.sub (.sub (.mul (.arg (.name .m)) (.arg (.name .newUpper))) .one) (.mul (.atom (.ref 9 30)) (.arg (.name .dk)))), (.sub (.sub (.mul (.arg (.name .m)) (.arg (.name .newLower))) .one) (.mul (.atom (.ref 9 30)) (.arg (.name .fk)))),
  (.div (.add (.atom (.ref 7 3)) (.atom (.ref 7 3))) (.nat 2)), (.div (.add (.atom (.ref 13 0)) (.atom (.ref 13 0))) (.nat 2)), (.add (.arg (.name .Cu)) (.atom (.ref 8 61))),
  (.mul (.arg (.name .Cu)) (.atom (.ref 8 61))), (.sub (.mul (.arg (.name .Cu)) (.atom (.ref 14 62))) (.atom (.ref 14 63))), (.sub (.mul (.arg (.name .Cu)) (.atom (.ref 14 63))) (.atom (.ref 13 0))),
  (.sub (.mul (.arg (.name .Cu)) (.atom (.ref 13 0))) (.atom (.ref 7 6))), (.sub (.atom (.ref 14 63)) (.mul (.atom (.ref 8 61)) (.atom (.ref 14 62)))), (.sub (.atom (.ref 13 0)) (.mul (.atom (.ref 8 61)) (.atom (.ref 14 63)))),
  (.sub (.atom (.ref 7 6)) (.mul (.atom (.ref 8 61)) (.atom (.ref 13 0)))), (.mul (.atom (.ref 12 27)) (.atom (.ref 14 60))), (.mul (.atom (.ref 12 27)) (.atom (.ref 14 62))),
  (.mul (.atom (.ref 12 27)) (.atom (.ref 14 63)))]
def w16 : List Step := [
  (.mul (.atom (.ref 13 27)) (.atom (.ref 14 0))), (.mul (.atom (.ref 13 27)) (.atom (.ref 8 6))), (.mul (.atom (.ref 13 27)) (.atom (.ref 8 7))),
  (.mul (.pow (.mul (.atom (.ref 10 32)) (.arg (.name .amplitude))) 2) (.div (.sub .one (.arg (.name .baseRate))) (.arg (.name .baseRate)))), (.mul (.atom (.ref 13 27)) (.atom (.ref 13 27))), (.mul .one (.atom (.ref 13 27))),
  (.mul (.atom (.ref 13 27)) .one), (.mul (.arg (.name .D)) (.mul .one (.atom (.ref 13 2)))), (.mul (.arg (.name .E)) (.mul .one (.atom (.ref 13 4)))),
  (.mul (.arg (.name .E)) (.atom (.ref 8 10))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 13 36)))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 13 35)))),
  (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 13 33)))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 13 31)))), (.mul (.atom (.ref 9 5)) (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1394)))) (.atom (.ref 15 52))) (.atom (.ref 13 36))))),
  (.mul (.atom (.ref 9 5)) (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1396)))) (.atom (.ref 15 51))) (.atom (.ref 13 35))))), (.mul (.atom (.ref 9 5)) (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1406)))) (.atom (.ref 15 43))) (.atom (.ref 13 33))))), (.mul (.atom (.ref 9 5)) (.mul .one (.sub (.sub (.mul .one (.mul .one (.atom (.input 1408)))) (.atom (.ref 15 41))) (.atom (.ref 13 31))))),
  (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 15 55)))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 15 53)))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 15 52)))),
  (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 15 51)))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 15 47)))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 15 45)))),
  (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 15 43)))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 15 41)))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 15 57)))),
  (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 14 58)))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 14 57)))), (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 14 49)))),
  (.mul (.atom (.ref 9 5)) (.mul .one (.atom (.ref 14 47)))), (.mul (.atom (.ref 9 5)) (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1713)))) (.atom (.ref 14 58))))), (.mul (.atom (.ref 9 5)) (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1714)))) (.atom (.ref 14 57))))),
  (.mul (.atom (.ref 9 5)) (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1715)))) (.atom (.ref 14 49))))), (.mul (.atom (.ref 9 5)) (.mul .one (.sub (.mul .one (.mul .one (.atom (.input 1716)))) (.atom (.ref 14 47))))), (.div (.add (.atom (.ref 8 11)) (.atom (.ref 8 12))) (.nat 2)),
  (.div (.add (.atom (.ref 8 15)) (.atom (.ref 8 16))) (.nat 2)), (.div (.add (.atom (.ref 8 17)) (.atom (.ref 8 17))) (.nat 2)), (.mul (.atom (.input 608)) (.atom (.ref 9 12))),
  (.div (.add (.atom (.ref 8 44)) (.atom (.ref 8 44))) (.nat 2)), (.div (.add (.atom (.ref 8 18)) (.atom (.ref 8 19))) (.nat 2)), (.div (.add (.atom (.ref 8 22)) (.atom (.ref 8 23))) (.nat 2)),
  (.div (.add (.atom (.ref 8 24)) (.atom (.ref 8 25))) (.nat 2)), (.div (.add (.atom (.ref 8 20)) (.atom (.ref 8 21))) (.nat 2)), (.mul (.atom (.input 612)) (.atom (.ref 9 12))),
  (.div (.add (.atom (.ref 8 26)) (.atom (.ref 8 26))) (.nat 2)), (.div (.add (.atom (.ref 8 27)) (.atom (.ref 14 10))) (.nat 2)), (.div (.add (.atom (.ref 8 30)) (.atom (.ref 8 31))) (.nat 2)),
  (.div (.add (.atom (.ref 8 32)) (.atom (.ref 8 33))) (.nat 2)), (.div (.add (.atom (.ref 8 28)) (.atom (.ref 8 29))) (.nat 2)), (.mul (.atom (.input 613)) (.atom (.ref 9 12))),
  (.div (.add (.atom (.ref 8 34)) (.atom (.ref 8 35))) (.nat 2)), (.div (.add (.atom (.ref 8 36)) (.atom (.ref 8 36))) (.nat 2)), (.mul (.atom (.ref 9 43)) (.atom (.ref 9 5))),
  (.mul (.atom (.ref 9 43)) (.atom (.ref 9 13))), (.mul (.atom (.ref 9 43)) (.atom (.ref 8 60))), (.mul (.atom (.ref 9 43)) (.atom (.ref 8 26))),
  (.mul (.atom (.ref 9 43)) (.atom (.ref 8 36))), (.mul (.atom (.ref 9 43)) (.atom (.ref 9 8))), (.mul (.atom (.input 612)) (.atom (.ref 9 5))),
  (.mul (.atom (.input 612)) (.atom (.ref 9 13))), (.mul (.atom (.input 612)) (.atom (.ref 8 60))), (.mul (.atom (.input 612)) (.atom (.ref 8 26))),
  (.mul (.atom (.input 612)) (.atom (.ref 8 36)))]

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeDefs01

/- Erdos1020General/TapeDefs02.lean -/
section FileTapeDefs02
/-! Shared arithmetic expressions in dependency order. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

def w17 : List Step := [
  (.mul (.atom (.input 612)) (.atom (.ref 10 8))), (.mul (.atom (.input 613)) (.atom (.ref 10 5))), (.mul (.atom (.input 613)) (.atom (.ref 10 13))),
  (.mul (.atom (.input 613)) (.atom (.ref 9 60))), (.mul (.atom (.input 613)) (.atom (.ref 9 26))), (.mul (.atom (.input 613)) (.atom (.ref 9 36))),
  (.mul (.atom (.input 613)) (.atom (.ref 10 8))), (.mul (.atom (.ref 10 51)) (.atom (.ref 10 5))), (.mul (.atom (.ref 10 51)) (.atom (.ref 10 13))),
  (.mul (.atom (.ref 10 51)) (.atom (.ref 9 60))), (.mul (.atom (.ref 10 51)) (.atom (.ref 9 26))), (.mul (.atom (.ref 10 51)) (.atom (.ref 9 36))),
  (.mul (.atom (.ref 10 51)) (.atom (.ref 10 8))), (.mul (.atom (.ref 10 39)) (.atom (.ref 9 60))), (.mul (.atom (.ref 10 39)) (.atom (.ref 9 26))),
  (.mul (.atom (.ref 10 39)) (.atom (.ref 9 36))), (.mul (.atom (.ref 10 40)) (.atom (.ref 9 60))), (.mul (.atom (.ref 10 40)) (.atom (.ref 9 26))),
  (.mul (.atom (.ref 10 40)) (.atom (.ref 9 36))), (.mul (.atom (.ref 10 41)) (.atom (.ref 9 60))), (.mul (.atom (.ref 10 41)) (.atom (.ref 9 26))),
  (.mul (.atom (.ref 10 41)) (.atom (.ref 9 36))), (.mul (.atom (.ref 10 42)) (.atom (.ref 9 60))), (.mul (.atom (.ref 10 42)) (.atom (.ref 9 26))),
  (.mul (.atom (.ref 10 42)) (.atom (.ref 9 36))), (.mul (.atom (.ref 10 39)) (.atom (.ref 10 40))), (.mul (.atom (.ref 10 41)) (.atom (.ref 10 42))),
  (.mul (.atom (.ref 16 16)) (.atom (.ref 10 5))), (.mul (.atom (.ref 16 16)) (.atom (.ref 10 8))), (.mul (.atom (.ref 16 16)) (.atom (.ref 10 13))),
  (.mul (.atom (.ref 16 16)) (.atom (.ref 9 26))), (.mul (.atom (.ref 16 16)) (.atom (.ref 9 36))), (.mul (.atom (.input 608)) (.atom (.ref 10 5))),
  (.mul (.atom (.input 608)) (.atom (.ref 10 8))), (.mul (.atom (.input 608)) (.atom (.ref 10 13))), (.mul (.atom (.input 608)) (.atom (.ref 9 26))),
  (.mul (.atom (.input 608)) (.atom (.ref 9 36)))]
def w18 : List Step := [
  (.mul .one (.atom (.ref 8 16))), (.mul .one (.atom (.ref 8 28))), (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 0)) .one) .zero)) (.atom (.ref 8 16))),
  (.div (.atom (.ref 17 60)) (.atom (.ref 8 50))), (.div (.atom (.ref 17 62)) (.atom (.ref 8 50))), (.div (.atom (.ref 17 63)) (.atom (.ref 8 50))),
  (.div (.atom (.ref 16 0)) (.atom (.ref 8 50))), (.mul (.atom (.ref 8 50)) (.arg (.name .m))), (.mul .one (.atom (.ref 8 60))),
  (.mul .one (.atom (.ref 8 61))), (.mul .one (.atom (.ref 8 62))), (.mul .one (.atom (.ref 8 63))),
  (.mul .one (.atom (.ref 7 0))), (.mul .one (.atom (.ref 7 1))), (.mul .one (.atom (.ref 7 2))),
  (.mul .one (.atom (.ref 7 3))), (.mul .one (.atom (.ref 8 59))), (.mul .one (.atom (.ref 7 15))),
  (.mul .one (.atom (.ref 7 16))), (.mul .one (.atom (.ref 7 17))), (.mul .one (.atom (.ref 7 18))),
  (.mul .one (.atom (.ref 7 19))), (.mul .one (.atom (.ref 7 20))), (.mul .one (.atom (.ref 7 21))),
  (.mul .one (.atom (.ref 7 22))), (.mul .one (.atom (.ref 7 23))), (.mul .one (.atom (.ref 7 30))),
  (.mul .one (.atom (.ref 7 32))), (.mul .one (.atom (.ref 7 33))), (.mul .one (.atom (.ref 7 34))),
  (.mul .one (.atom (.ref 7 36))), (.mul .one (.atom (.ref 7 38))), (.mul .one (.atom (.ref 7 40))),
  (.mul .one (.sub (.mul .one (.atom (.ref 16 1))) (.atom (.ref 8 59)))), (.mul (.atom (.ref 8 50)) (.arg (.name .N))), (.sub (.atom (.ref 6 10)) (.arg (.rank .prev))),
  (.sub (.atom (.ref 6 10)) (.arg (.rank .two))), (.div (.atom (.input 4)) (.atom (.ref 8 50))), (.div .zero (.atom (.ref 8 50))),
  (.div (.atom (.input 13)) (.atom (.ref 8 50))), (.div (.atom (.input 26)) (.atom (.ref 8 50))), (.mul .one (.atom (.ref 6 57))),
  (.div (.atom (.input 54)) (.atom (.ref 8 50))), (.div (.atom (.input 56)) (.atom (.ref 8 50))), (.mul (.atom (.ref 6 60)) (.arg (.name .fac))),
  (.mul .one (.atom (.ref 6 61))), (.mul .one (.div (.sub (.mul (.arg (.name .b)) (.sub (.atom (.ref 14 14)) (.mul (.atom (.ref 5 9)) (.atom (.ref 6 57))))) (.mul (.arg (.name .B)) (.atom (.ref 14 15)))) (.atom (.ref 15 48)))), (.div (.atom (.input 91)) (.atom (.ref 8 50))),
  (.div (.atom (.input 86)) (.atom (.ref 8 50))), (.mul .one (.atom (.ref 5 20))), (.mul .one (.atom (.ref 5 27))),
  (.mul .one (.atom (.ref 5 32))), (.mul .one (.atom (.ref 5 35))), (.mul .one (.atom (.ref 5 37))),
  (.mul .one (.atom (.ref 5 28))), (.mul .one (.atom (.ref 5 42))), (.mul .one (.atom (.ref 5 2))),
  (.mul .one (.atom (.ref 5 3))), (.mul .one (.atom (.ref 5 4))), (.mul .one (.atom (.ref 5 0))),
  (.mul .one (.atom (.ref 5 53))), (.mul .one (.atom (.ref 6 53))), (.mul .one (.atom (.ref 5 1))),
  (.mul .one (.atom (.ref 5 58)))]
def w19 : List Step := [
  (.mul .one (.atom (.ref 7 62))), (.mul .one (.atom (.ref 7 54))), (.mul .one (.atom (.ref 7 55))),
  (.mul .one (.atom (.ref 7 52))), (.mul .one (.atom (.ref 7 63))), (.mul .one (.atom (.ref 5 3))),
  (.mul .one (.sub (.atom (.ref 15 29)) (.atom (.ref 6 27)))), (.mul (.atom (.ref 6 9)) (.arg (.name .fac))), (.sub .one (.atom (.ref 7 61))),
  (.sub .one (.atom (.ref 7 57))), (.div (.sub (.mul (.arg (.name .b)) (.mul .one (.add (.add (.atom (.ref 13 2)) (.atom (.ref 13 5))) (.atom (.ref 14 4))))) (.mul (.arg (.name .B)) (.atom (.ref 5 7)))) (.atom (.ref 16 48))), (.sub (.atom (.ref 5 7)) (.atom (.input 47))),
  (.sub (.atom (.ref 6 20)) (.atom (.input 47))), (.sub (.atom (.ref 5 16)) (.atom (.input 128))), (.sub (.atom (.ref 5 17)) (.atom (.input 139))),
  (.sub (.atom (.ref 5 18)) (.atom (.input 148))), (.mul (.atom (.ref 12 5)) (.atom (.ref 5 34))), (.mul (.atom (.ref 12 5)) (.atom (.ref 5 32))),
  (.mul (.atom (.ref 12 5)) (.atom (.ref 5 31))), (.mul (.atom (.ref 12 5)) (.atom (.ref 5 33))), (.mul (.atom (.ref 12 5)) (.atom (.ref 5 35))),
  (.mul (.atom (.ref 12 5)) (.atom (.ref 5 36))), (.mul (.atom (.ref 12 5)) (.atom (.ref 5 6))), (.mul (.atom (.ref 12 5)) (.atom (.ref 5 29))),
  (.mul (.atom (.ref 12 5)) (.atom (.ref 5 28))), (.div (.add (.atom (.ref 5 45)) (.atom (.ref 5 45))) (.nat 2)), (.div (.add (.atom (.ref 5 46)) (.atom (.ref 5 46))) (.nat 2)),
  (.mul (.atom (.ref 12 5)) (.atom (.ref 5 30))), (.div (.add (.atom (.ref 5 47)) (.atom (.ref 5 47))) (.nat 2)), (.mul (.atom (.ref 12 5)) (.atom (.ref 5 5))),
  (.mul (.atom (.ref 12 5)) (.atom (.ref 5 4))), (.div (.add (.mul (.atom (.ref 12 6)) (.atom (.ref 5 34))) (.mul (.atom (.ref 12 7)) (.atom (.ref 5 34)))) (.nat 2)), (.mul (.atom (.ref 12 6)) (.atom (.ref 5 29))),
  (.mul (.atom (.ref 12 7)) (.atom (.ref 5 29))), (.div (.add (.mul (.atom (.ref 12 9)) (.atom (.ref 5 34))) (.mul (.atom (.ref 12 10)) (.atom (.ref 5 34)))) (.nat 2)), (.mul (.atom (.ref 12 9)) (.atom (.ref 5 29))),
  (.mul (.atom (.ref 12 10)) (.atom (.ref 5 29))), (.div (.add (.mul (.atom (.ref 12 6)) (.atom (.ref 5 35))) (.mul (.atom (.ref 12 7)) (.atom (.ref 5 35)))) (.nat 2)), (.mul (.atom (.ref 12 6)) (.atom (.ref 5 30))),
  (.mul (.atom (.ref 12 7)) (.atom (.ref 5 30))), (.div (.add (.mul (.atom (.ref 12 9)) (.atom (.ref 5 35))) (.mul (.atom (.ref 12 10)) (.atom (.ref 5 35)))) (.nat 2)), (.mul (.atom (.ref 12 9)) (.atom (.ref 5 30))),
  (.mul (.atom (.ref 12 10)) (.atom (.ref 5 30))), (.div (.add (.mul (.atom (.ref 12 6)) (.atom (.ref 5 32))) (.mul (.atom (.ref 12 7)) (.atom (.ref 5 32)))) (.nat 2)), (.mul (.atom (.ref 12 6)) (.atom (.ref 5 28))),
  (.mul (.atom (.ref 12 7)) (.atom (.ref 5 28))), (.div (.add (.mul (.atom (.ref 12 9)) (.atom (.ref 5 32))) (.mul (.atom (.ref 12 10)) (.atom (.ref 5 32)))) (.nat 2)), (.mul (.atom (.ref 12 9)) (.atom (.ref 5 28))),
  (.mul (.atom (.ref 12 10)) (.atom (.ref 5 28))), (.div (.add (.atom (.ref 5 48)) (.atom (.ref 5 48))) (.nat 2)), (.div (.add (.atom (.ref 5 49)) (.atom (.ref 5 49))) (.nat 2)),
  (.div (.add (.atom (.ref 5 50)) (.atom (.ref 5 50))) (.nat 2)), (.div (.add (.atom (.ref 5 52)) (.atom (.ref 5 52))) (.nat 2)), (.mul (.atom (.ref 12 5)) (.atom (.ref 5 23))),
  (.mul (.atom (.ref 12 5)) (.atom (.ref 5 22))), (.div (.add (.atom (.ref 5 58)) (.atom (.ref 5 58))) (.nat 2)), (.div (.add (.atom (.ref 5 59)) (.atom (.ref 5 59))) (.nat 2)),
  (.mul (.atom (.ref 12 5)) (.atom (.ref 5 24))), (.div (.add (.atom (.ref 5 60)) (.atom (.ref 5 60))) (.nat 2)), (.mul (.atom (.ref 12 5)) (.atom (.ref 5 27))),
  (.mul (.atom (.ref 12 5)) (.atom (.ref 5 20))), (.mul (.atom (.ref 12 5)) (.atom (.ref 5 19))), (.div (.add (.atom (.ref 5 61)) (.atom (.ref 5 61))) (.nat 2)),
  (.div (.add (.atom (.ref 5 62)) (.atom (.ref 5 62))) (.nat 2))]
def w20 : List Step := [
  (.mul (.atom (.ref 13 5)) (.atom (.ref 6 21))), (.div (.add (.atom (.ref 6 63)) (.atom (.ref 6 63))) (.nat 2)), (.mul (.atom (.ref 13 5)) (.atom (.ref 6 26))),
  (.mul (.atom (.ref 13 5)) (.atom (.ref 6 25))), (.div (.add (.mul (.atom (.ref 13 6)) (.atom (.ref 6 23))) (.mul (.atom (.ref 13 7)) (.atom (.ref 6 23)))) (.nat 2)), (.mul (.atom (.ref 13 6)) (.atom (.ref 6 20))),
  (.mul (.atom (.ref 13 7)) (.atom (.ref 6 20))), (.div (.add (.mul (.atom (.ref 13 9)) (.atom (.ref 6 23))) (.mul (.atom (.ref 13 10)) (.atom (.ref 6 23)))) (.nat 2)), (.mul (.atom (.ref 13 9)) (.atom (.ref 6 20))),
  (.mul (.atom (.ref 13 10)) (.atom (.ref 6 20))), (.div (.add (.mul (.atom (.ref 13 6)) (.atom (.ref 6 24))) (.mul (.atom (.ref 13 7)) (.atom (.ref 6 24)))) (.nat 2)), (.mul (.atom (.ref 13 6)) (.atom (.ref 6 21))),
  (.mul (.atom (.ref 13 7)) (.atom (.ref 6 21))), (.div (.add (.mul (.atom (.ref 13 9)) (.atom (.ref 6 24))) (.mul (.atom (.ref 13 10)) (.atom (.ref 6 24)))) (.nat 2)), (.mul (.atom (.ref 13 9)) (.atom (.ref 6 21))),
  (.mul (.atom (.ref 13 10)) (.atom (.ref 6 21))), (.div (.add (.mul (.atom (.ref 13 6)) (.atom (.ref 6 22))) (.mul (.atom (.ref 13 7)) (.atom (.ref 6 22)))) (.nat 2)), (.mul (.atom (.ref 13 6)) (.atom (.ref 6 19))),
  (.mul (.atom (.ref 13 7)) (.atom (.ref 6 19))), (.div (.add (.mul (.atom (.ref 13 9)) (.atom (.ref 6 22))) (.mul (.atom (.ref 13 10)) (.atom (.ref 6 22)))) (.nat 2)), (.mul (.atom (.ref 13 9)) (.atom (.ref 6 19))),
  (.mul (.atom (.ref 13 10)) (.atom (.ref 6 19))), (.div (.add (.atom (.ref 5 0)) (.atom (.ref 5 0))) (.nat 2)), (.div (.add (.atom (.ref 5 1)) (.atom (.ref 5 1))) (.nat 2)),
  (.div (.add (.atom (.ref 5 2)) (.atom (.ref 5 2))) (.nat 2)), (.div (.add (.atom (.ref 5 4)) (.atom (.ref 5 4))) (.nat 2)), (.mul (.atom (.ref 13 5)) (.atom (.ref 7 16))),
  (.mul (.atom (.ref 13 5)) (.atom (.ref 7 15))), (.mul (.atom (.ref 13 5)) (.atom (.ref 7 14))), (.mul (.atom (.ref 13 5)) (.mul .one (.atom (.ref 7 46)))),
  (.mul (.atom (.ref 13 5)) (.mul .one (.atom (.ref 7 43)))), (.mul (.atom (.ref 13 5)) (.mul .one (.atom (.ref 7 54)))), (.mul (.atom (.ref 13 5)) (.mul .one (.atom (.ref 6 0)))),
  (.mul (.atom (.ref 13 5)) (.atom (.ref 7 24))), (.mul (.atom (.ref 13 5)) (.atom (.ref 7 22))), (.mul (.atom (.ref 13 5)) (.atom (.ref 7 21))),
  (.mul (.atom (.ref 13 5)) (.atom (.ref 7 23))), (.mul (.atom (.ref 13 5)) (.atom (.ref 7 25))), (.mul (.atom (.ref 13 5)) (.atom (.ref 7 26))),
  (.mul (.atom (.ref 13 5)) (.atom (.ref 7 18))), (.mul (.atom (.ref 13 5)) (.atom (.ref 7 17))), (.div (.add (.atom (.ref 5 10)) (.atom (.ref 5 10))) (.nat 2)),
  (.div (.add (.atom (.ref 5 11)) (.atom (.ref 5 11))) (.nat 2)), (.mul (.atom (.ref 13 5)) (.atom (.ref 7 19))), (.div (.add (.atom (.ref 5 12)) (.atom (.ref 5 12))) (.nat 2)),
  (.mul (.atom (.ref 13 6)) (.atom (.ref 7 24))), (.mul (.atom (.ref 13 7)) (.atom (.ref 7 24))), (.mul (.atom (.ref 13 6)) (.atom (.ref 7 18))),
  (.mul (.atom (.ref 13 7)) (.atom (.ref 7 18))), (.mul (.atom (.ref 13 9)) (.atom (.ref 7 24))), (.mul (.atom (.ref 13 10)) (.atom (.ref 7 24))),
  (.mul (.atom (.ref 13 9)) (.atom (.ref 7 18))), (.mul (.atom (.ref 13 10)) (.atom (.ref 7 18))), (.mul (.atom (.ref 13 6)) (.atom (.ref 7 25))),
  (.mul (.atom (.ref 13 7)) (.atom (.ref 7 25))), (.mul (.atom (.ref 13 6)) (.atom (.ref 7 19))), (.mul (.atom (.ref 13 7)) (.atom (.ref 7 19))),
  (.mul (.atom (.ref 13 9)) (.atom (.ref 7 25))), (.mul (.atom (.ref 13 10)) (.atom (.ref 7 25))), (.mul (.atom (.ref 13 9)) (.atom (.ref 7 19))),
  (.mul (.atom (.ref 13 10)) (.atom (.ref 7 19))), (.mul (.atom (.ref 13 6)) (.atom (.ref 7 22))), (.mul (.atom (.ref 13 7)) (.atom (.ref 7 22))),
  (.mul (.atom (.ref 13 6)) (.atom (.ref 7 17)))]
def w21 : List Step := [
  (.mul (.atom (.ref 14 7)) (.atom (.ref 8 17))), (.mul (.atom (.ref 14 9)) (.atom (.ref 8 22))), (.mul (.atom (.ref 14 10)) (.atom (.ref 8 22))),
  (.mul (.atom (.ref 14 9)) (.atom (.ref 8 17))), (.mul (.atom (.ref 14 10)) (.atom (.ref 8 17))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 30)))),
  (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 33)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 38)))), (.div (.add (.atom (.ref 6 13)) (.atom (.ref 6 13))) (.nat 2)),
  (.div (.add (.atom (.ref 6 14)) (.atom (.ref 6 14))) (.nat 2)), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 29)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 31)))),
  (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 36)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 40)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 34)))),
  (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 41)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 47)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 49)))),
  (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 45)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 51)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 52)))),
  (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 60)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 59)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 56)))),
  (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 61)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 50)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 44)))),
  (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 39)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 48)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 55)))),
  (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 57)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 63)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 8 62)))),
  (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 7 1)))), (.mul (.atom (.ref 14 5)) (.mul .one (.atom (.ref 7 2)))), (.mul (.atom (.ref 14 5)) (.atom (.ref 7 15))),
  (.mul (.atom (.ref 14 5)) (.atom (.ref 7 14))), (.mul (.atom (.ref 14 5)) (.atom (.ref 7 13))), (.sub (.sub .one (.arg (.name .Fm))) (.atom (.ref 9 57))),
  (.mul (.atom (.ref 7 39)) (.sub (.atom (.ref 18 48)) (.atom (.ref 9 57)))), (.div (.mul (.arg (.name .fac)) (.sub .one (.atom (.ref 9 60)))) (.arg (.name .b))), (.neg (.div (.mul (.arg (.name .fac)) (.sub (.atom (.ref 9 60)) (.mul (.mul (.add (.atom (.ref 18 48)) (.mul (.arg (.name .B)) (.atom (.ref 18 27)))) (.atom (.ref 9 57))) (.atom (.ref 6 23))))) (.arg (.name .b)))),
  (.div (.add (.atom (.ref 6 25)) (.atom (.ref 6 25))) (.nat 2)), (.div (.add (.atom (.ref 6 26)) (.atom (.ref 6 26))) (.nat 2)), (.div (.add (.atom (.ref 6 27)) (.atom (.ref 6 27))) (.nat 2)),
  (.div (.add (.atom (.ref 6 52)) (.atom (.ref 6 52))) (.nat 2)), (.div (.add (.atom (.ref 6 62)) (.atom (.ref 6 62))) (.nat 2)), (.div (.add (.atom (.ref 5 6)) (.atom (.ref 5 6))) (.nat 2)),
  (.div (.add (.atom (.ref 5 7)) (.atom (.ref 5 7))) (.nat 2)), (.div (.add (.atom (.ref 5 9)) (.atom (.ref 5 9))) (.nat 2)), (.div (.add (.atom (.ref 5 13)) (.atom (.ref 5 13))) (.nat 2)),
  (.div (.add (.atom (.ref 5 14)) (.atom (.ref 5 14))) (.nat 2)), (.div (.add (.atom (.ref 5 16)) (.atom (.ref 5 16))) (.nat 2)), (.div (.add (.atom (.ref 5 20)) (.atom (.ref 5 20))) (.nat 2)),
  (.mul (.atom (.ref 5 21)) (.atom (.ref 14 5))), (.mul (.atom (.ref 5 21)) (.atom (.ref 14 8))), (.mul (.atom (.ref 5 21)) (.atom (.ref 14 13))),
  (.div (.add (.atom (.ref 5 22)) (.atom (.ref 5 22))) (.nat 2)), (.div (.add (.atom (.ref 5 24)) (.atom (.ref 5 24))) (.nat 2)), (.div (.add (.atom (.ref 5 28)) (.atom (.ref 5 28))) (.nat 2)),
  (.div (.add (.atom (.ref 5 29)) (.atom (.ref 5 29))) (.nat 2)), (.div (.add (.atom (.ref 5 31)) (.atom (.ref 5 31))) (.nat 2)), (.div (.add (.atom (.ref 5 35)) (.atom (.ref 5 35))) (.nat 2)),
  (.mul (.atom (.ref 5 36)) (.atom (.ref 14 5)))]
def w22 : List Step := [
  (.mul (.atom (.ref 6 36)) (.atom (.ref 15 8))), (.mul (.atom (.ref 6 36)) (.atom (.ref 15 13))), (.div (.atom (.input 602)) (.mul (.arg (.name .m)) (.atom (.ref 12 50)))),
  (.div (.atom (.ref 19 27)) (.mul (.add .one (.atom (.ref 16 32))) (.atom (.ref 10 22)))), (.sub (.atom (.ref 6 37)) (.arg (.name .baseRate))), (.sub (.arg (.name .highRate)) (.atom (.ref 6 37))),
  (.sub (.atom (.ref 6 39)) (.atom (.ref 6 40))), (.mul (.arg (.name .B)) (.atom (.ref 8 39))), (.add (.atom (.ref 15 49)) (.atom (.ref 6 40))),
  (.mul (.atom (.ref 6 41)) (.atom (.input 614))), (.mul (.atom (.ref 6 38)) (.atom (.ref 6 41))), (.add (.atom (.ref 6 39)) (.atom (.ref 15 49))),
  (.div (.atom (.ref 6 47)) (.atom (.ref 12 50))), (.sub .one (.div (.arg (.rank .prev)) (.atom (.ref 10 10)))), (.sub .one (.div (.arg (.rank .two)) (.atom (.ref 10 10)))),
  (.div (.atom (.ref 10 10)) (.arg (.name .r))), (.div (.atom (.ref 10 10)) (.arg (.rank .prev))), (.div (.atom (.ref 10 10)) (.arg (.rank .two))),
  (.sub (.sub (.mul (.atom (.ref 6 53)) (.atom (.ref 21 63))) (.atom (.ref 20 0))) (.mul (.atom (.ref 6 54)) (.atom (.ref 21 62)))), (.sub (.sub (.mul (.atom (.ref 6 53)) (.atom (.ref 20 0))) (.atom (.ref 14 6))) (.mul (.atom (.ref 6 54)) (.atom (.ref 21 63)))), (.sub (.sub (.mul (.atom (.ref 6 53)) (.atom (.ref 14 6))) (.atom (.ref 14 7))) (.mul (.atom (.ref 6 54)) (.atom (.ref 20 0)))),
  (.div (.add (.atom (.ref 6 62)) (.atom (.ref 6 62))) (.nat 2)), (.div (.add (.atom (.ref 6 63)) (.atom (.ref 6 63))) (.nat 2)), (.div (.add (.atom (.ref 5 0)) (.atom (.ref 5 0))) (.nat 2)),
  (.mul (.atom (.ref 19 27)) (.sub (.sub (.mul (.atom (.ref 6 53)) (.atom (.ref 21 62))) (.atom (.ref 21 63))) (.mul (.atom (.ref 6 54)) (.atom (.ref 21 60))))), (.add (.mul (.atom (.ref 15 47)) (.div (.add (.mul (.mul (.arg (.name .m)) (.sub .one (.atom (.ref 14 8)))) (.atom (.input 614))) (.mul (.sub (.sub (.mul (.arg (.name .m)) (.atom (.ref 14 8))) .one) (.atom (.ref 6 45))) (.atom (.input 616)))) (.atom (.ref 16 30)))) (.mul (.arg (.name .Bt)) (.div (.add (.mul (.mul (.arg (.name .m)) (.sub .one (.atom (.ref 14 9)))) (.atom (.input 615))) (.mul (.sub (.sub (.mul (.arg (.name .m)) (.atom (.ref 14 9))) .one) (.atom (.ref 6 45))) (.atom (.input 617)))) (.atom (.ref 16 30))))), (.sub (.atom (.ref 12 34)) (.atom (.ref 12 45))),
  (.sub (.atom (.ref 12 36)) (.atom (.ref 12 47))), (.sub (.mul .one (.mul .one (.mul .one (.atom (.input 735))))) (.atom (.ref 12 48))), (.sub (.mul .one (.mul .one (.mul .one (.atom (.input 741))))) (.atom (.ref 12 49))),
  (.div .one (.atom (.ref 7 23))), (.mul (.atom (.ref 15 5)) (.atom (.ref 10 35))), (.mul (.atom (.ref 15 7)) (.atom (.ref 10 35))),
  (.mul (.atom (.ref 15 6)) (.atom (.ref 10 35))), (.mul (.atom (.ref 15 10)) (.atom (.ref 10 35))), (.mul (.atom (.ref 15 9)) (.atom (.ref 10 35))),
  (.mul (.atom (.ref 14 19)) (.atom (.ref 10 35))), (.mul (.atom (.ref 14 18)) (.atom (.ref 10 35))), (.mul (.atom (.ref 20 10)) (.atom (.ref 10 35))),
  (.mul (.atom (.ref 14 27)) (.atom (.ref 10 35))), (.mul (.atom (.ref 15 5)) (.atom (.ref 10 33))), (.mul (.atom (.ref 15 5)) (.atom (.ref 10 34))),
  (.mul (.atom (.ref 15 5)) (.atom (.ref 10 32))), (.mul (.atom (.ref 15 5)) (.atom (.ref 10 38))), (.mul (.atom (.ref 15 5)) (.atom (.ref 10 31))),
  (.mul (.atom (.ref 15 5)) (.atom (.ref 10 29))), (.mul (.atom (.ref 15 5)) (.atom (.ref 10 30))), (.mul (.atom (.ref 15 5)) (.atom (.ref 10 28))),
  (.mul (.atom (.ref 15 5)) (.atom (.ref 10 37))), (.mul (.atom (.ref 15 5)) (.atom (.ref 10 36))), (.mul (.atom (.ref 15 8)) (.atom (.ref 10 35))),
  (.mul (.atom (.ref 15 13)) (.atom (.ref 10 35))), (.mul (.atom (.ref 14 26)) (.atom (.ref 10 35))), (.mul (.atom (.ref 14 36)) (.atom (.ref 10 35))),
  (.mul (.atom (.ref 15 5)) (.atom (.ref 10 46))), (.mul (.atom (.ref 15 7)) (.atom (.ref 10 46))), (.mul (.atom (.ref 15 6)) (.atom (.ref 10 46))),
  (.mul (.atom (.ref 15 10)) (.atom (.ref 10 46))), (.mul (.atom (.ref 15 9)) (.atom (.ref 10 46))), (.mul (.atom (.ref 14 19)) (.atom (.ref 10 46))),
  (.mul (.atom (.ref 14 18)) (.atom (.ref 10 46))), (.mul (.atom (.ref 20 10)) (.atom (.ref 10 46))), (.mul (.atom (.ref 14 27)) (.atom (.ref 10 46))),
  (.mul (.atom (.ref 15 5)) (.atom (.ref 10 44)))]
def w23 : List Step := [
  (.mul (.atom (.ref 16 5)) (.atom (.ref 11 45))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 43))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 49))),
  (.mul (.atom (.ref 16 5)) (.atom (.ref 11 42))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 40))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 41))),
  (.mul (.atom (.ref 16 5)) (.atom (.ref 11 39))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 48))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 47))),
  (.mul (.atom (.ref 16 5)) (.atom (.ref 11 51))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 50))), (.div (.add (.atom (.ref 6 10)) (.atom (.ref 6 10))) (.nat 2)),
  (.div (.add (.atom (.ref 6 12)) (.atom (.ref 6 12))) (.nat 2)), (.mul (.atom (.ref 16 8)) (.atom (.ref 11 46))), (.mul (.atom (.ref 16 13)) (.atom (.ref 11 46))),
  (.mul (.atom (.ref 15 26)) (.atom (.ref 11 46))), (.mul (.atom (.ref 15 36)) (.atom (.ref 11 46))), (.sub (.sub (.atom (.ref 9 34)) (.mul (.arg (.name .D)) (.atom (.ref 11 33)))) (.mul (.arg (.name .E)) (.atom (.ref 11 44)))),
  (.mul (.atom (.ref 16 5)) (.sub (.sub (.atom (.ref 9 35)) (.mul (.arg (.name .D)) (.atom (.ref 11 34)))) (.mul (.arg (.name .E)) (.atom (.ref 11 45))))), (.mul (.atom (.ref 16 5)) (.sub (.sub (.atom (.ref 9 32)) (.mul (.arg (.name .D)) (.atom (.ref 11 32)))) (.mul (.arg (.name .E)) (.atom (.ref 11 43))))), (.mul (.atom (.ref 16 5)) (.sub (.sub (.atom (.ref 9 6)) (.mul (.arg (.name .D)) (.atom (.ref 11 38)))) (.mul (.arg (.name .E)) (.atom (.ref 11 49))))),
  (.sub (.sub (.atom (.ref 9 29)) (.mul (.arg (.name .D)) (.atom (.ref 11 29)))) (.mul (.arg (.name .E)) (.atom (.ref 11 40)))), (.mul (.atom (.ref 16 5)) (.sub (.sub (.atom (.ref 9 30)) (.mul (.arg (.name .D)) (.atom (.ref 11 30)))) (.mul (.arg (.name .E)) (.atom (.ref 11 41))))), (.mul (.atom (.ref 16 5)) (.sub (.sub (.atom (.ref 9 28)) (.mul (.arg (.name .D)) (.atom (.ref 11 28)))) (.mul (.arg (.name .E)) (.atom (.ref 11 39))))),
  (.mul (.atom (.ref 16 5)) (.sub (.sub (.atom (.ref 9 5)) (.mul (.arg (.name .D)) (.atom (.ref 11 37)))) (.mul (.arg (.name .E)) (.atom (.ref 11 48))))), (.mul (.atom (.ref 16 5)) (.sub (.sub (.atom (.ref 9 4)) (.mul (.arg (.name .D)) (.atom (.ref 11 36)))) (.mul (.arg (.name .E)) (.atom (.ref 11 47))))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 9))),
  (.mul (.atom (.ref 16 7)) (.atom (.ref 11 9))), (.mul (.atom (.ref 16 6)) (.atom (.ref 11 9))), (.mul (.atom (.ref 16 10)) (.atom (.ref 11 9))),
  (.mul (.atom (.ref 16 9)) (.atom (.ref 11 9))), (.mul (.atom (.ref 15 19)) (.atom (.ref 11 9))), (.mul (.atom (.ref 15 18)) (.atom (.ref 11 9))),
  (.mul (.atom (.ref 21 10)) (.atom (.ref 11 9))), (.mul (.atom (.ref 15 27)) (.atom (.ref 11 9))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 7))),
  (.mul (.atom (.ref 16 5)) (.atom (.ref 11 8))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 6))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 13))),
  (.mul (.atom (.ref 16 5)) (.atom (.ref 11 5))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 3))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 4))),
  (.mul (.atom (.ref 16 5)) (.atom (.ref 11 2))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 12))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 11))),
  (.mul (.atom (.ref 16 8)) (.atom (.ref 11 9))), (.mul (.atom (.ref 16 13)) (.atom (.ref 11 9))), (.mul (.atom (.ref 15 26)) (.atom (.ref 11 9))),
  (.mul (.atom (.ref 15 36)) (.atom (.ref 11 9))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 21))), (.mul (.atom (.ref 16 7)) (.atom (.ref 11 21))),
  (.mul (.atom (.ref 16 6)) (.atom (.ref 11 21))), (.mul (.atom (.ref 16 10)) (.atom (.ref 11 21))), (.mul (.atom (.ref 16 9)) (.atom (.ref 11 21))),
  (.mul (.atom (.ref 15 19)) (.atom (.ref 11 21))), (.mul (.atom (.ref 15 18)) (.atom (.ref 11 21))), (.mul (.atom (.ref 21 10)) (.atom (.ref 11 21))),
  (.mul (.atom (.ref 15 27)) (.atom (.ref 11 21))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 19))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 20))),
  (.mul (.atom (.ref 16 5)) (.atom (.ref 11 18))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 25))), (.mul (.atom (.ref 16 5)) (.atom (.ref 11 17))),
  (.mul (.atom (.ref 16 5)) (.atom (.ref 11 15)))]
def w24 : List Step := [
  (.mul (.atom (.ref 17 5)) (.atom (.ref 12 16))), (.mul (.atom (.ref 17 5)) (.atom (.ref 12 14))), (.mul (.atom (.ref 17 5)) (.atom (.ref 12 24))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 12 23))), (.mul (.atom (.ref 17 5)) (.atom (.ref 12 27))), (.mul (.atom (.ref 17 5)) (.atom (.ref 12 26))),
  (.div (.add (.atom (.ref 7 14)) (.atom (.ref 7 14))) (.nat 2)), (.div (.add (.atom (.ref 7 16)) (.atom (.ref 7 16))) (.nat 2)), (.mul (.atom (.ref 17 8)) (.atom (.ref 12 21))),
  (.mul (.atom (.ref 17 13)) (.atom (.ref 12 21))), (.mul (.atom (.ref 16 26)) (.atom (.ref 12 21))), (.mul (.atom (.ref 16 36)) (.atom (.ref 12 21))),
  (.sub (.sub (.atom (.ref 10 23)) (.mul (.arg (.name .D)) (.atom (.ref 12 7)))) (.mul (.arg (.name .E)) (.atom (.ref 12 19)))), (.mul (.atom (.ref 17 5)) (.sub (.sub (.atom (.ref 10 24)) (.mul (.arg (.name .D)) (.atom (.ref 12 8)))) (.mul (.arg (.name .E)) (.atom (.ref 12 20))))), (.mul (.atom (.ref 17 5)) (.sub (.sub (.atom (.ref 10 22)) (.mul (.arg (.name .D)) (.atom (.ref 12 6)))) (.mul (.arg (.name .E)) (.atom (.ref 12 18))))),
  (.mul (.atom (.ref 17 5)) (.sub (.sub (.atom (.ref 10 27)) (.mul (.arg (.name .D)) (.atom (.ref 12 13)))) (.mul (.arg (.name .E)) (.atom (.ref 12 25))))), (.sub (.sub (.atom (.ref 10 20)) (.mul (.arg (.name .D)) (.atom (.ref 12 3)))) (.mul (.arg (.name .E)) (.atom (.ref 12 15)))), (.mul (.atom (.ref 17 5)) (.sub (.sub (.atom (.ref 10 21)) (.mul (.arg (.name .D)) (.atom (.ref 12 4)))) (.mul (.arg (.name .E)) (.atom (.ref 12 16))))),
  (.mul (.atom (.ref 17 5)) (.sub (.sub (.atom (.ref 10 19)) (.mul (.arg (.name .D)) (.atom (.ref 12 2)))) (.mul (.arg (.name .E)) (.atom (.ref 12 14))))), (.mul (.atom (.ref 17 5)) (.sub (.sub (.atom (.ref 10 26)) (.mul (.arg (.name .D)) (.atom (.ref 12 12)))) (.mul (.arg (.name .E)) (.atom (.ref 12 24))))), (.mul (.atom (.ref 17 5)) (.sub (.sub (.atom (.ref 10 25)) (.mul (.arg (.name .D)) (.atom (.ref 12 11)))) (.mul (.arg (.name .E)) (.atom (.ref 12 23))))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 13))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 11))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 15))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 12))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 14))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 9))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 10))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 8))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 7))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 5))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 6))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 4))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 19))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 3))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 1))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 2))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 0))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 18))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 17))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 34))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 32))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 36))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 33))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 35))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 30))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 31))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 29))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 27))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 25))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 26))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 24))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 39))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 23))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 21))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 22))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 20))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 38))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 37))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 45))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 43))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 44))), (.mul (.atom (.ref 17 5)) (.atom (.ref 14 42))),
  (.mul (.atom (.ref 17 5)) (.atom (.ref 14 41)))]
def w25 : List Step := [
  (.mul (.atom (.ref 18 5)) (.atom (.ref 15 40))), (.mul (.atom (.ref 18 5)) (.atom (.ref 15 47))), (.mul (.atom (.ref 18 5)) (.atom (.ref 15 46))),
  (.div (.add (.atom (.ref 8 19)) (.atom (.ref 8 19))) (.nat 2)), (.mul (.atom (.ref 18 5)) (.atom (.ref 15 48))), (.mul (.atom (.ref 18 5)) (.atom (.ref 15 49))),
  (.mul (.atom (.ref 18 5)) (.sub (.sub (.atom (.ref 12 16)) (.mul (.arg (.name .D)) (.atom (.ref 15 19)))) (.mul (.arg (.name .E)) (.atom (.ref 15 39))))), (.mul (.atom (.ref 18 5)) (.sub (.sub (.atom (.ref 12 15)) (.mul (.arg (.name .D)) (.atom (.ref 15 18)))) (.mul (.arg (.name .E)) (.atom (.ref 15 38))))), (.mul (.atom (.ref 18 5)) (.sub (.sub (.atom (.ref 12 14)) (.mul (.arg (.name .D)) (.atom (.ref 15 17)))) (.mul (.arg (.name .E)) (.atom (.ref 15 37))))),
  (.mul (.atom (.ref 18 5)) (.atom (.ref 15 58))), (.mul (.atom (.ref 18 7)) (.atom (.ref 15 58))), (.mul (.atom (.ref 18 6)) (.atom (.ref 15 58))),
  (.mul (.atom (.ref 18 10)) (.atom (.ref 15 58))), (.mul (.atom (.ref 18 9)) (.atom (.ref 15 58))), (.mul (.atom (.ref 17 19)) (.atom (.ref 15 58))),
  (.mul (.atom (.ref 17 18)) (.atom (.ref 15 58))), (.mul (.atom (.ref 23 10)) (.atom (.ref 15 58))), (.mul (.atom (.ref 17 27)) (.atom (.ref 15 58))),
  (.mul (.atom (.ref 18 5)) (.atom (.ref 15 56))), (.mul (.atom (.ref 18 5)) (.atom (.ref 15 57))), (.mul (.atom (.ref 18 5)) (.atom (.ref 15 55))),
  (.mul (.atom (.ref 18 5)) (.atom (.ref 14 6))), (.mul (.atom (.ref 18 5)) (.atom (.ref 15 54))), (.mul (.atom (.ref 18 7)) (.atom (.ref 15 54))),
  (.mul (.atom (.ref 18 6)) (.atom (.ref 15 54))), (.mul (.atom (.ref 18 10)) (.atom (.ref 15 54))), (.mul (.atom (.ref 18 9)) (.atom (.ref 15 54))),
  (.mul (.atom (.ref 17 19)) (.atom (.ref 15 54))), (.mul (.atom (.ref 17 18)) (.atom (.ref 15 54))), (.mul (.atom (.ref 23 10)) (.atom (.ref 15 54))),
  (.mul (.atom (.ref 17 27)) (.atom (.ref 15 54))), (.mul (.atom (.ref 18 5)) (.atom (.ref 15 52))), (.mul (.atom (.ref 18 5)) (.atom (.ref 15 53))),
  (.mul (.atom (.ref 18 5)) (.atom (.ref 15 51))), (.mul (.atom (.ref 18 5)) (.atom (.ref 14 5))), (.mul (.atom (.ref 18 5)) (.atom (.ref 14 4))),
  (.mul (.atom (.ref 18 5)) (.atom (.ref 14 14))), (.mul (.atom (.ref 18 7)) (.atom (.ref 14 14))), (.mul (.atom (.ref 18 6)) (.atom (.ref 14 14))),
  (.mul (.atom (.ref 18 10)) (.atom (.ref 14 14))), (.mul (.atom (.ref 18 9)) (.atom (.ref 14 14))), (.mul (.atom (.ref 17 19)) (.atom (.ref 14 14))),
  (.mul (.atom (.ref 17 18)) (.atom (.ref 14 14))), (.mul (.atom (.ref 23 10)) (.atom (.ref 14 14))), (.mul (.atom (.ref 17 27)) (.atom (.ref 14 14))),
  (.mul (.atom (.ref 18 5)) (.atom (.ref 14 12))), (.mul (.atom (.ref 18 5)) (.atom (.ref 14 13))), (.mul (.atom (.ref 18 5)) (.atom (.ref 14 11))),
  (.mul (.atom (.ref 18 5)) (.atom (.ref 14 26))), (.mul (.atom (.ref 18 5)) (.atom (.ref 14 10))), (.mul (.atom (.ref 18 7)) (.atom (.ref 14 10))),
  (.mul (.atom (.ref 18 6)) (.atom (.ref 14 10))), (.mul (.atom (.ref 18 10)) (.atom (.ref 14 10))), (.mul (.atom (.ref 18 9)) (.atom (.ref 14 10))),
  (.mul (.atom (.ref 17 19)) (.atom (.ref 14 10))), (.mul (.atom (.ref 17 18)) (.atom (.ref 14 10))), (.mul (.atom (.ref 23 10)) (.atom (.ref 14 10))),
  (.mul (.atom (.ref 17 27)) (.atom (.ref 14 10))), (.mul (.atom (.ref 18 5)) (.atom (.ref 14 8))), (.mul (.atom (.ref 18 5)) (.atom (.ref 14 9))),
  (.mul (.atom (.ref 18 5)) (.atom (.ref 14 7))), (.mul (.atom (.ref 18 5)) (.atom (.ref 14 25))), (.mul (.atom (.ref 18 5)) (.atom (.ref 14 24))),
  (.mul (.atom (.ref 18 5)) (.atom (.ref 14 28)))]

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeDefs02

/- Erdos1020General/TapeDefs03.lean -/
section FileTapeDefs03
/-! Shared arithmetic expressions in dependency order. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

def w26 : List Step := [
  (.mul (.atom (.ref 19 5)) (.atom (.ref 15 27))), (.mul (.atom (.ref 19 5)) (.mul .one (.atom (.ref 15 37)))), (.mul (.atom (.ref 19 5)) (.mul .one (.atom (.ref 15 35)))),
  (.mul (.atom (.ref 19 5)) (.mul .one (.atom (.ref 15 41)))), (.mul (.atom (.ref 19 5)) (.mul .one (.atom (.ref 15 31)))), (.mul (.atom (.ref 19 5)) (.mul .one (.atom (.ref 15 29)))),
  (.mul (.atom (.ref 19 5)) (.mul .one (.atom (.ref 15 39)))), (.sub (.sub (.atom (.ref 13 24)) (.mul (.arg (.name .E)) (.atom (.ref 16 56)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 12)))), (.mul (.atom (.ref 19 5)) (.sub (.sub (.atom (.ref 13 25)) (.mul (.arg (.name .E)) (.atom (.ref 16 57)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 13))))),
  (.mul (.atom (.ref 19 5)) (.sub (.sub (.atom (.ref 13 22)) (.mul (.arg (.name .E)) (.atom (.ref 16 55)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 11))))), (.mul (.atom (.ref 19 5)) (.sub (.sub (.atom (.ref 12 6)) (.mul (.arg (.name .E)) (.atom (.ref 15 6)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 26))))), (.sub (.sub (.atom (.ref 13 18)) (.mul (.arg (.name .E)) (.atom (.ref 16 52)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 8)))),
  (.mul (.atom (.ref 19 5)) (.sub (.sub (.atom (.ref 13 19)) (.mul (.arg (.name .E)) (.atom (.ref 16 53)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 9))))), (.mul (.atom (.ref 19 5)) (.sub (.sub (.atom (.ref 13 17)) (.mul (.arg (.name .E)) (.atom (.ref 16 51)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 7))))), (.mul (.atom (.ref 19 5)) (.sub (.sub (.atom (.ref 12 5)) (.mul (.arg (.name .E)) (.atom (.ref 15 5)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 25))))),
  (.mul (.atom (.ref 19 5)) (.sub (.sub (.atom (.ref 12 4)) (.mul (.arg (.name .E)) (.atom (.ref 15 4)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 24))))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 49))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 47))),
  (.mul (.atom (.ref 19 5)) (.atom (.ref 15 48))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 46))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 52))),
  (.mul (.atom (.ref 19 5)) (.atom (.ref 15 45))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 43))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 44))),
  (.mul (.atom (.ref 19 5)) (.atom (.ref 15 42))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 51))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 50))),
  (.mul (.atom (.ref 19 5)) (.atom (.ref 15 60))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 58))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 59))),
  (.mul (.atom (.ref 19 5)) (.atom (.ref 15 57))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 63))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 56))),
  (.mul (.atom (.ref 19 5)) (.atom (.ref 15 54))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 55))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 53))),
  (.mul (.atom (.ref 19 5)) (.atom (.ref 15 62))), (.mul (.atom (.ref 19 5)) (.atom (.ref 15 61))), (.mul (.atom (.ref 19 5)) (.atom (.ref 14 1))),
  (.mul (.atom (.ref 19 5)) (.atom (.ref 14 0))), (.mul (.atom (.ref 19 5)) (.sub (.sub (.atom (.ref 12 15)) (.mul (.arg (.name .E)) (.atom (.ref 15 52)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 63))))), (.mul (.atom (.ref 19 5)) (.sub (.sub (.atom (.ref 12 14)) (.mul (.arg (.name .E)) (.atom (.ref 15 51)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 62))))),
  (.mul (.atom (.ref 19 5)) (.sub (.sub (.atom (.ref 12 13)) (.mul (.arg (.name .E)) (.atom (.ref 15 50)))) (.mul (.arg (.name .T1)) (.atom (.ref 15 61))))), (.mul (.atom (.ref 10 37)) (.atom (.ref 10 37))), (.mul (.atom (.ref 8 25)) (.atom (.ref 19 5))),
  (.mul (.atom (.ref 8 25)) (.atom (.ref 19 8))), (.mul (.atom (.ref 8 25)) (.atom (.ref 19 13))), (.mul (.atom (.ref 8 25)) (.atom (.ref 18 26))),
  (.mul (.atom (.ref 8 25)) (.atom (.ref 18 36))), (.mul (.atom (.ref 8 26)) (.atom (.ref 19 5))), (.mul (.atom (.ref 8 26)) (.atom (.ref 19 8))),
  (.mul (.atom (.ref 8 26)) (.atom (.ref 19 13))), (.mul (.atom (.ref 8 26)) (.atom (.ref 18 26))), (.mul (.atom (.ref 8 26)) (.atom (.ref 18 36)))]
def w27 : List Step := [
  (.sub (.mul (.atom (.ref 8 3)) .one) .zero), (.sub (.mul (.atom (.ref 8 4)) .one) .zero), (.sub (.mul (.atom (.ref 8 5)) .one) .zero),
  (.sub (.mul (.atom (.ref 8 6)) .one) .zero), (.div (.atom (.ref 8 7)) (.atom (.ref 8 7))), (.div (.atom (.input 602)) (.atom (.ref 8 7))),
  (.div (.atom (.input 608)) (.atom (.ref 8 7))), (.mul .one (.atom (.ref 8 17))), (.div (.atom (.input 695)) (.atom (.ref 8 7))),
  (.div (.atom (.input 710)) (.atom (.ref 8 7))), (.sub (.atom (.ref 8 34)) (.atom (.ref 8 7))), (.div (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 13))) (.atom (.ref 25 12))) (.atom (.ref 8 35))),
  (.div (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 25 15))) (.atom (.ref 25 14))) (.atom (.ref 8 35))), (.div (.sub (.mul (.atom (.ref 8 5)) (.atom (.ref 25 17))) (.mul .one (.atom (.input 844)))) (.atom (.ref 8 35))), (.add (.div (.sub (.mul (.atom (.ref 8 6)) (.atom (.ref 25 10))) (.atom (.ref 25 21))) (.atom (.ref 8 35))) .zero),
  (.div (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 15))) (.atom (.ref 25 13))) (.atom (.ref 8 35))), (.div (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 25 17))) (.atom (.ref 25 16))) (.atom (.ref 8 35))), (.add (.div (.sub (.mul (.atom (.ref 8 5)) (.atom (.ref 25 10))) (.atom (.ref 25 20))) (.atom (.ref 8 35))) .zero),
  (.div (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 16))) (.atom (.ref 25 14))) (.atom (.ref 8 35))), (.div (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 25 19))) (.atom (.ref 25 18))) (.atom (.ref 8 35))), (.div (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 17))) (.atom (.ref 25 15))) (.atom (.ref 8 35))),
  (.add (.div (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 25 10))) (.atom (.ref 25 19))) (.atom (.ref 8 35))) .zero), (.div (.add (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 35))) (.atom (.ref 25 34))) (.atom (.ref 25 51))) (.atom (.ref 8 36))), (.div (.add (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 25 37))) (.atom (.ref 25 36))) (.atom (.ref 25 59))) (.atom (.ref 8 36))),
  (.div (.add (.sub (.mul (.atom (.ref 8 5)) (.atom (.ref 25 39))) (.mul .one (.atom (.input 991)))) (.atom (.ref 25 63))) (.atom (.ref 8 36))), (.add (.div (.add (.sub (.mul (.atom (.ref 8 6)) (.atom (.ref 16 15))) (.atom (.ref 25 43))) (.atom (.ref 24 1))) (.atom (.ref 8 36))) .zero), (.div (.add (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 37))) (.atom (.ref 25 35))) (.atom (.ref 25 52))) (.atom (.ref 8 36))),
  (.div (.add (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 25 39))) (.atom (.ref 25 38))) (.atom (.ref 25 60))) (.atom (.ref 8 36))), (.add (.div (.add (.sub (.mul (.atom (.ref 8 5)) (.atom (.ref 16 15))) (.atom (.ref 25 42))) (.atom (.ref 24 0))) (.atom (.ref 8 36))) .zero), (.div (.add (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 38))) (.atom (.ref 25 36))) (.atom (.ref 25 53))) (.atom (.ref 8 36))),
  (.div (.add (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 25 41))) (.atom (.ref 25 40))) (.atom (.ref 25 61))) (.atom (.ref 8 36))), (.div (.add (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 39))) (.atom (.ref 25 37))) (.atom (.ref 25 54))) (.atom (.ref 8 36))), (.add (.div (.add (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 16 15))) (.atom (.ref 25 41))) (.atom (.ref 25 62))) (.atom (.ref 8 36))) .zero),
  (.div (.add (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 52))) (.atom (.ref 25 51))) (.atom (.ref 25 59))) (.atom (.ref 8 36))), (.div (.add (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 25 54))) (.atom (.ref 25 53))) (.atom (.ref 25 63))) (.atom (.ref 8 36))), (.add (.div (.add (.sub (.mul (.atom (.ref 8 5)) (.atom (.ref 25 56))) (.mul .one (.atom (.input 1031)))) (.atom (.ref 24 1))) (.atom (.ref 8 36))) .zero),
  (.div (.add (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 54))) (.atom (.ref 25 52))) (.atom (.ref 25 60))) (.atom (.ref 8 36))), (.add (.div (.add (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 25 56))) (.atom (.ref 25 55))) (.atom (.ref 24 0))) (.atom (.ref 8 36))) .zero), (.div (.add (.sub (.mul (.atom (.ref 8 3)) (.atom (.ref 25 60))) (.atom (.ref 25 59))) (.atom (.ref 25 63))) (.atom (.ref 8 36))),
  (.add (.div (.add (.sub (.mul (.atom (.ref 8 4)) (.atom (.ref 25 62))) (.atom (.ref 25 61))) (.atom (.ref 24 1))) (.atom (.ref 8 36))) .zero), (.sub (.mul (.atom (.ref 8 37)) .one) .zero), (.sub (.mul (.atom (.ref 8 38)) .one) .zero),
  (.sub (.mul (.atom (.ref 8 39)) .one) .zero), (.sub (.mul (.atom (.ref 8 40)) .one) .zero), (.div (.atom (.ref 8 34)) (.atom (.ref 17 50))),
  (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 38)) (.atom (.ref 24 46))) (.atom (.ref 24 47))) (.arg (.name .m)))), (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 37)) (.atom (.ref 24 45))) (.atom (.ref 24 38))) (.arg (.name .m)))), (.add (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 39)) (.atom (.ref 8 41))) (.atom (.ref 24 44))) (.arg (.name .m)))) .zero),
  (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 38)) (.atom (.ref 24 45))) (.atom (.ref 24 46))) (.arg (.name .m)))), (.add (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 37)) (.atom (.ref 8 41))) (.atom (.ref 24 37))) (.arg (.name .m)))) .zero), (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 37)) (.atom (.ref 24 46))) (.atom (.ref 24 53))) (.arg (.name .m)))),
  (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 38)) (.atom (.ref 24 38))) (.atom (.ref 24 53))) (.arg (.name .m)))), (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 39)) (.atom (.ref 24 45))) (.atom (.ref 24 52))) (.arg (.name .m)))), (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 37)) (.atom (.ref 24 37))) (.atom (.ref 24 39))) (.arg (.name .m)))),
  (.add (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 40)) (.atom (.ref 8 41))) (.atom (.ref 24 51))) (.arg (.name .m)))) .zero), (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 39)) (.atom (.ref 24 46))) (.atom (.ref 24 57))) (.arg (.name .m)))), (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 38)) (.atom (.ref 24 52))) (.atom (.ref 24 57))) (.arg (.name .m)))),
  (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 40)) (.atom (.ref 24 45))) (.atom (.ref 24 56))) (.arg (.name .m)))), (.add (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 42)) (.atom (.ref 8 41))) (.atom (.ref 24 55))) (.arg (.name .m)))) .zero), (.sub (.mul (.atom (.ref 8 42)) .one) .zero),
  (.sub (.mul (.atom (.ref 8 43)) .one) .zero), (.mul .one (.atom (.ref 8 45))), (.mul .one (.atom (.ref 8 41))),
  (.mul (.atom (.ref 24 27)) (.div (.sub (.mul (.atom (.ref 8 38)) (.atom (.ref 24 37))) (.atom (.ref 24 38))) (.arg (.name .m))))]
def w28 : List Step := [
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 25 44))) (.atom (.ref 25 52))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 25 37))) (.atom (.ref 25 40))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 25 44))) (.atom (.ref 24 0))) (.arg (.name .m)))),
  (.add (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 43)) (.atom (.ref 9 41))) (.mul .one (.atom (.input 146)))) (.arg (.name .m)))) .zero), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 25 47))) (.atom (.ref 24 1))) (.arg (.name .m)))), (.sub (.mul (.atom (.ref 9 47)) .one) .zero),
  (.sub (.mul (.atom (.ref 9 48)) .one) .zero), (.mul .one (.atom (.ref 9 46))), (.mul .one (.sub (.atom (.ref 9 46)) (.atom (.ref 15 20)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 29))) (.atom (.ref 23 28))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 23 31))) (.atom (.ref 23 30))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 23 34))) (.atom (.ref 23 33))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 40)) (.atom (.ref 24 1))) (.atom (.ref 23 38))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 42)) (.atom (.ref 25 47))) (.mul .one (.atom (.input 408)))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 43)) (.atom (.ref 25 46))) (.mul .one (.atom (.input 406)))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 48)) (.atom (.ref 25 45))) (.mul .one (.atom (.input 404)))) (.arg (.name .m)))), (.add (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 47)) (.atom (.ref 9 41))) (.mul .one (.atom (.input 402)))) (.arg (.name .m)))) .zero), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 31))) (.atom (.ref 23 29))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 23 34))) (.atom (.ref 23 32))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 24 1))) (.atom (.ref 23 37))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 40)) (.atom (.ref 25 47))) (.atom (.ref 23 43))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 42)) (.atom (.ref 25 46))) (.mul .one (.atom (.input 355)))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 43)) (.atom (.ref 25 45))) (.mul .one (.atom (.input 353)))) (.arg (.name .m)))), (.add (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 48)) (.atom (.ref 9 41))) (.mul .one (.atom (.input 351)))) (.arg (.name .m)))) .zero),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 32))) (.atom (.ref 23 30))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 23 36))) (.atom (.ref 23 35))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 23 41))) (.atom (.ref 23 40))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 40)) (.atom (.ref 25 53))) (.atom (.ref 23 47))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 42)) (.atom (.ref 25 38))) (.mul .one (.atom (.input 426)))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 43)) (.atom (.ref 25 37))) (.mul .one (.atom (.input 424)))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 34))) (.atom (.ref 23 31))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 24 1))) (.atom (.ref 23 36))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 25 47))) (.atom (.ref 23 42))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 40)) (.atom (.ref 25 46))) (.atom (.ref 23 49))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 42)) (.atom (.ref 25 45))) (.mul .one (.atom (.input 249)))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 36))) (.atom (.ref 23 32))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 23 41))) (.atom (.ref 23 39))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 25 53))) (.atom (.ref 23 46))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 40)) (.atom (.ref 25 38))) (.atom (.ref 23 54))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 42)) (.atom (.ref 25 37))) (.mul .one (.atom (.input 362)))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 37))) (.atom (.ref 23 33))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 23 42))) (.atom (.ref 23 40))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 25 57))) (.atom (.ref 23 48))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 40)) (.atom (.ref 25 52))) (.atom (.ref 23 56))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 42)) (.atom (.ref 25 44))) (.mul .one (.atom (.input 440)))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 24 1))) (.atom (.ref 23 34))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 25 47))) (.atom (.ref 23 41))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 39))) (.atom (.ref 23 35))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 23 45))) (.atom (.ref 23 44))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 23 52))) (.atom (.ref 23 51))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 40)) (.atom (.ref 25 39))) (.atom (.ref 23 60))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 41))) (.atom (.ref 23 36))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 25 53))) (.atom (.ref 23 45))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 25 38))) (.atom (.ref 23 53))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 40)) (.atom (.ref 25 37))) (.atom (.ref 23 62))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 42))) (.atom (.ref 23 37))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 25 57))) (.atom (.ref 23 46))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 25 52))) (.atom (.ref 23 55))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 40)) (.atom (.ref 25 44))) (.atom (.ref 23 63))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 43))) (.atom (.ref 23 38))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 37)) (.atom (.ref 23 49))) (.atom (.ref 23 47))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 39)) (.atom (.ref 25 56))) (.atom (.ref 23 56))) (.arg (.name .m)))), (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 40)) (.atom (.ref 25 51))) (.atom (.ref 22 0))) (.arg (.name .m)))),
  (.mul (.atom (.ref 25 27)) (.div (.sub (.mul (.atom (.ref 9 38)) (.atom (.ref 23 45))) (.atom (.ref 23 39))) (.arg (.name .m))))]
def w29 : List Step := [
  (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 24 52))) (.atom (.ref 24 50))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 39)) (.atom (.ref 26 39))) (.atom (.ref 24 59))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 26 53))) (.atom (.ref 24 41))) (.arg (.name .m)))),
  (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 26 38))) (.atom (.ref 24 52))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 26 57))) (.atom (.ref 24 42))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 26 52))) (.atom (.ref 24 53))) (.arg (.name .m)))),
  (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 24 49))) (.atom (.ref 24 43))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 26 56))) (.atom (.ref 24 54))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 24 46))) (.atom (.ref 24 40))) (.arg (.name .m)))),
  (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 24 53))) (.atom (.ref 24 51))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 39)) (.atom (.ref 26 40))) (.atom (.ref 24 61))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 24 50))) (.atom (.ref 24 44))) (.arg (.name .m)))),
  (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 24 58))) (.atom (.ref 24 57))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 24 52))) (.atom (.ref 24 45))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 26 39))) (.atom (.ref 24 58))) (.arg (.name .m)))),
  (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 24 53))) (.atom (.ref 24 46))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 26 40))) (.atom (.ref 24 59))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 24 54))) (.atom (.ref 24 47))) (.arg (.name .m)))),
  (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 24 62))) (.atom (.ref 24 60))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 26 56))) (.atom (.ref 24 49))) (.arg (.name .m)))), (.mul (.atom (.ref 26 27)) (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 24 55))) (.atom (.ref 24 48))) (.arg (.name .m)))),
  (.sub (.mul (.atom (.ref 9 7)) .zero) (.div (.atom (.input 4)) (.arg (.name .rho)))), (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 9 0))) (.atom (.ref 10 59))) (.arg (.name .m))), (.sub (.mul (.atom (.ref 9 7)) (.atom (.input 4))) (.div (.atom (.input 13)) (.arg (.name .rho)))),
  (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 10 59))) (.atom (.ref 10 56))) (.arg (.name .m))), (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 9 0))) (.atom (.ref 10 61))) (.arg (.name .m))), (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 9 3))) (.atom (.ref 10 61))) (.arg (.name .m))),
  (.mul (.atom (.ref 17 61)) (.atom (.ref 9 8))), (.mul (.atom (.ref 17 57)) (.atom (.ref 9 8))), (.mul (.mul (.mul (.atom (.ref 17 22)) (.atom (.ref 15 39))) (.atom (.ref 17 57))) (.atom (.ref 9 9))),
  (.sub (.atom (.ref 10 49)) (.atom (.input 47))), (.mul (.atom (.ref 9 0)) (.atom (.ref 9 0))), (.mul (.atom (.ref 10 59)) (.atom (.ref 9 0))),
  (.mul (.atom (.ref 9 0)) (.atom (.ref 10 59))), (.mul (.atom (.ref 10 59)) (.atom (.ref 10 59))), (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 10 59))) (.atom (.ref 10 57))) (.arg (.name .m))),
  (.div (.sub (.mul (.atom (.ref 10 39)) (.atom (.ref 9 0))) (.atom (.ref 10 62))) (.arg (.name .m))), (.div (.sub (.mul (.atom (.ref 10 39)) (.atom (.ref 10 59))) (.atom (.ref 10 58))) (.arg (.name .m))), (.mul (.atom (.ref 9 3)) (.atom (.ref 9 0))),
  (.mul (.atom (.ref 9 0)) (.atom (.ref 9 3))), (.mul (.atom (.ref 9 3)) (.atom (.ref 10 59))), (.mul (.atom (.ref 10 59)) (.atom (.ref 9 3))),
  (.div (.sub (.mul (.atom (.ref 10 37)) (.atom (.ref 9 3))) (.atom (.ref 9 1))) (.arg (.name .m))), (.div (.sub (.mul (.atom (.ref 10 39)) (.atom (.ref 9 3))) (.atom (.ref 9 2))) (.arg (.name .m))), (.mul (.atom (.ref 9 3)) (.atom (.ref 9 3))),
  (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 10 56))) (.atom (.ref 10 54))) (.arg (.name .m))), (.div (.sub (.mul (.atom (.ref 10 38)) (.atom (.ref 10 61))) (.atom (.ref 10 57))) (.arg (.name .m))), (.mul (.atom (.ref 22 5)) (.atom (.ref 10 50))),
  (.div (.add (.atom (.ref 9 16)) (.atom (.ref 9 16))) (.nat 2)), (.div (.add (.atom (.ref 9 17)) (.atom (.ref 9 17))) (.nat 2)), (.div (.add (.atom (.ref 9 18)) (.atom (.ref 9 18))) (.nat 2)),
  (.div (.add (.atom (.ref 9 19)) (.atom (.ref 9 19))) (.nat 2)), (.div (.add (.atom (.ref 9 20)) (.atom (.ref 9 20))) (.nat 2)), (.div (.add (.atom (.ref 9 21)) (.atom (.ref 9 21))) (.nat 2)),
  (.div (.add (.atom (.ref 9 22)) (.atom (.ref 9 22))) (.nat 2)), (.mul (.atom (.ref 22 5)) (.atom (.ref 10 49))), (.div (.add (.atom (.ref 9 23)) (.atom (.ref 9 23))) (.nat 2)),
  (.div (.add (.atom (.ref 9 24)) (.atom (.ref 9 24))) (.nat 2)), (.div (.add (.atom (.ref 9 27)) (.atom (.ref 9 27))) (.nat 2)), (.div (.add (.atom (.ref 9 29)) (.atom (.ref 9 29))) (.nat 2)),
  (.div (.add (.atom (.ref 9 30)) (.atom (.ref 9 30))) (.nat 2)), (.mul (.atom (.ref 22 6)) (.atom (.ref 10 50))), (.mul (.atom (.ref 22 7)) (.atom (.ref 10 50))),
  (.mul (.atom (.ref 22 6)) (.atom (.ref 10 49)))]
def w30 : List Step := [
  (.mul (.atom (.ref 23 7)) (.atom (.ref 11 49))), (.mul (.atom (.ref 23 9)) (.atom (.ref 11 50))), (.mul (.atom (.ref 23 10)) (.atom (.ref 11 50))),
  (.mul (.atom (.ref 23 9)) (.atom (.ref 11 49))), (.mul (.atom (.ref 23 10)) (.atom (.ref 11 49))), (.div (.add (.mul (.atom (.ref 23 14)) (.atom (.ref 11 50))) (.mul (.atom (.ref 23 15)) (.atom (.ref 11 50)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 23 14)) (.atom (.ref 11 49))) (.mul (.atom (.ref 23 15)) (.atom (.ref 11 49)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 23 21)) (.atom (.ref 11 50))) (.mul (.atom (.ref 23 22)) (.atom (.ref 11 50)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 23 21)) (.atom (.ref 11 49))) (.mul (.atom (.ref 23 22)) (.atom (.ref 11 49)))) (.nat 2)),
  (.mul (.atom (.ref 23 5)) (.atom (.ref 10 6))), (.div (.add (.atom (.ref 10 53)) (.atom (.ref 10 53))) (.nat 2)), (.div (.add (.atom (.ref 10 54)) (.atom (.ref 10 54))) (.nat 2)),
  (.div (.add (.atom (.ref 10 57)) (.atom (.ref 10 57))) (.nat 2)), (.div (.add (.atom (.ref 10 59)) (.atom (.ref 10 59))) (.nat 2)), (.div (.add (.atom (.ref 10 60)) (.atom (.ref 10 60))) (.nat 2)),
  (.div (.add (.atom (.ref 10 61)) (.atom (.ref 10 61))) (.nat 2)), (.div (.add (.atom (.ref 9 0)) (.atom (.ref 9 0))) (.nat 2)), (.div (.add (.atom (.ref 9 2)) (.atom (.ref 9 2))) (.nat 2)),
  (.div (.add (.atom (.ref 9 3)) (.atom (.ref 9 3))) (.nat 2)), (.div (.add (.mul (.atom (.ref 23 6)) (.atom (.ref 10 6))) (.mul (.atom (.ref 23 7)) (.atom (.ref 10 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 23 9)) (.atom (.ref 10 6))) (.mul (.atom (.ref 23 10)) (.atom (.ref 10 6)))) (.nat 2)),
  (.div (.add (.atom (.ref 9 26)) (.atom (.ref 9 26))) (.nat 2)), (.div (.add (.atom (.ref 9 27)) (.atom (.ref 9 27))) (.nat 2)), (.div (.add (.atom (.ref 9 28)) (.atom (.ref 9 28))) (.nat 2)),
  (.mul (.atom (.ref 23 5)) (.atom (.ref 10 0))), (.mul (.atom (.ref 23 5)) (.atom (.ref 11 59))), (.mul (.atom (.ref 23 5)) (.atom (.ref 11 56))),
  (.mul (.atom (.ref 23 5)) (.atom (.ref 11 54))), (.mul (.atom (.ref 23 5)) (.atom (.ref 11 52))), (.mul (.atom (.ref 23 5)) (.atom (.ref 11 51))),
  (.mul (.atom (.ref 23 5)) (.atom (.ref 11 61))), (.mul (.atom (.ref 23 5)) (.atom (.ref 11 57))), (.mul (.atom (.ref 23 5)) (.atom (.ref 11 55))),
  (.mul (.atom (.ref 23 5)) (.atom (.ref 11 53))), (.div (.add (.atom (.ref 9 29)) (.atom (.ref 9 29))) (.nat 2)), (.mul (.atom (.ref 23 5)) (.atom (.ref 10 3))),
  (.mul (.atom (.ref 23 5)) (.atom (.ref 11 60))), (.mul (.atom (.ref 23 5)) (.atom (.ref 10 1))), (.mul (.atom (.ref 23 5)) (.atom (.ref 10 4))),
  (.mul (.atom (.ref 23 5)) (.atom (.ref 11 62))), (.mul (.atom (.ref 23 5)) (.atom (.ref 11 58))), (.div (.add (.atom (.ref 9 30)) (.atom (.ref 9 30))) (.nat 2)),
  (.div (.add (.atom (.ref 9 31)) (.atom (.ref 9 31))) (.nat 2)), (.mul (.atom (.ref 23 5)) (.atom (.ref 10 2))), (.div (.add (.atom (.ref 9 32)) (.atom (.ref 9 32))) (.nat 2)),
  (.div (.add (.atom (.ref 9 33)) (.atom (.ref 9 33))) (.nat 2)), (.div (.add (.atom (.ref 9 34)) (.atom (.ref 9 34))) (.nat 2)), (.div (.add (.atom (.ref 9 35)) (.atom (.ref 9 35))) (.nat 2)),
  (.div (.add (.atom (.ref 9 36)) (.atom (.ref 9 36))) (.nat 2)), (.div (.add (.atom (.ref 9 37)) (.atom (.ref 9 37))) (.nat 2)), (.div (.add (.atom (.ref 9 38)) (.atom (.ref 9 38))) (.nat 2)),
  (.div (.add (.atom (.ref 9 39)) (.atom (.ref 9 39))) (.nat 2)), (.div (.add (.atom (.ref 9 40)) (.atom (.ref 9 40))) (.nat 2)), (.div (.add (.atom (.ref 9 43)) (.atom (.ref 9 43))) (.nat 2)),
  (.mul (.atom (.ref 23 6)) (.atom (.ref 10 0))), (.mul (.atom (.ref 23 7)) (.atom (.ref 10 0))), (.mul (.atom (.ref 23 6)) (.atom (.ref 11 59))),
  (.mul (.atom (.ref 23 7)) (.atom (.ref 11 59))), (.div (.add (.mul (.atom (.ref 23 6)) (.atom (.ref 11 56))) (.mul (.atom (.ref 23 7)) (.atom (.ref 11 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 23 6)) (.atom (.ref 11 61))) (.mul (.atom (.ref 23 7)) (.atom (.ref 11 61)))) (.nat 2)),
  (.mul (.atom (.ref 23 6)) (.atom (.ref 10 3))), (.mul (.atom (.ref 23 7)) (.atom (.ref 10 3))), (.mul (.atom (.ref 23 9)) (.atom (.ref 10 0))),
  (.mul (.atom (.ref 23 10)) (.atom (.ref 10 0)))]
def w31 : List Step := [
  (.mul (.atom (.ref 24 9)) (.atom (.ref 12 59))), (.mul (.atom (.ref 24 10)) (.atom (.ref 12 59))), (.div (.add (.mul (.atom (.ref 24 9)) (.atom (.ref 12 56))) (.mul (.atom (.ref 24 10)) (.atom (.ref 12 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 24 9)) (.atom (.ref 12 61))) (.mul (.atom (.ref 24 10)) (.atom (.ref 12 61)))) (.nat 2)), (.mul (.atom (.ref 24 9)) (.atom (.ref 11 3))), (.mul (.atom (.ref 24 10)) (.atom (.ref 11 3))),
  (.mul (.atom (.ref 24 6)) (.atom (.ref 12 54))), (.mul (.atom (.ref 24 7)) (.atom (.ref 12 54))), (.div (.add (.mul (.atom (.ref 24 6)) (.atom (.ref 12 57))) (.mul (.atom (.ref 24 7)) (.atom (.ref 12 57)))) (.nat 2)),
  (.mul (.atom (.ref 24 8)) (.atom (.ref 11 0))), (.mul (.atom (.ref 24 12)) (.atom (.ref 11 0))), (.mul (.atom (.ref 24 11)) (.atom (.ref 11 0))),
  (.mul (.atom (.ref 24 8)) (.atom (.ref 12 59))), (.mul (.atom (.ref 24 9)) (.atom (.ref 12 54))), (.mul (.atom (.ref 24 10)) (.atom (.ref 12 54))),
  (.div (.add (.mul (.atom (.ref 24 9)) (.atom (.ref 12 57))) (.mul (.atom (.ref 24 10)) (.atom (.ref 12 57)))) (.nat 2)), (.mul (.atom (.ref 24 13)) (.atom (.ref 11 0))), (.mul (.atom (.ref 24 11)) (.atom (.ref 12 59))),
  (.mul (.atom (.ref 24 12)) (.atom (.ref 12 59))), (.mul (.atom (.ref 24 13)) (.atom (.ref 12 59))), (.div (.add (.mul (.atom (.ref 24 6)) (.atom (.ref 12 55))) (.mul (.atom (.ref 24 7)) (.atom (.ref 12 55)))) (.nat 2)),
  (.mul (.atom (.ref 24 8)) (.atom (.ref 11 3))), (.mul (.atom (.ref 24 12)) (.atom (.ref 11 3))), (.mul (.atom (.ref 24 11)) (.atom (.ref 11 3))),
  (.mul (.atom (.ref 24 8)) (.atom (.ref 12 61))), (.mul (.atom (.ref 24 12)) (.atom (.ref 12 61))), (.mul (.atom (.ref 24 11)) (.atom (.ref 12 61))),
  (.mul (.atom (.ref 24 8)) (.atom (.ref 11 1))), (.div (.add (.mul (.atom (.ref 24 9)) (.atom (.ref 12 55))) (.mul (.atom (.ref 24 10)) (.atom (.ref 12 55)))) (.nat 2)), (.mul (.atom (.ref 24 13)) (.atom (.ref 11 3))),
  (.mul (.atom (.ref 24 13)) (.atom (.ref 12 61))), (.mul (.atom (.ref 24 13)) (.atom (.ref 11 1))), (.mul (.atom (.ref 24 6)) (.atom (.ref 12 52))),
  (.mul (.atom (.ref 24 7)) (.atom (.ref 12 52))), (.mul (.atom (.ref 24 8)) (.atom (.ref 12 56))), (.mul (.atom (.ref 24 12)) (.atom (.ref 12 56))),
  (.mul (.atom (.ref 24 11)) (.atom (.ref 12 56))), (.mul (.atom (.ref 24 8)) (.atom (.ref 12 57))), (.mul (.atom (.ref 24 12)) (.atom (.ref 12 57))),
  (.mul (.atom (.ref 24 11)) (.atom (.ref 12 57))), (.mul (.atom (.ref 24 8)) (.atom (.ref 12 54))), (.mul (.atom (.ref 24 9)) (.atom (.ref 12 52))),
  (.mul (.atom (.ref 24 10)) (.atom (.ref 12 52))), (.mul (.atom (.ref 24 13)) (.atom (.ref 12 56))), (.mul (.atom (.ref 24 13)) (.atom (.ref 12 57))),
  (.mul (.atom (.ref 24 13)) (.atom (.ref 12 54))), (.div (.add (.atom (.ref 9 5)) (.atom (.ref 9 5))) (.nat 2)), (.div (.add (.atom (.ref 9 6)) (.atom (.ref 9 6))) (.nat 2)),
  (.div (.add (.atom (.ref 9 7)) (.atom (.ref 9 7))) (.nat 2)), (.div (.add (.atom (.ref 9 10)) (.atom (.ref 9 10))) (.nat 2)), (.div (.add (.atom (.ref 9 12)) (.atom (.ref 9 12))) (.nat 2)),
  (.div (.add (.atom (.ref 9 13)) (.atom (.ref 9 13))) (.nat 2)), (.div (.add (.atom (.ref 9 16)) (.atom (.ref 9 16))) (.nat 2)), (.mul (.atom (.ref 24 5)) (.atom (.ref 11 5))),
  (.mul (.atom (.ref 24 5)) (.atom (.ref 12 63))), (.div (.add (.atom (.ref 9 35)) (.atom (.ref 9 35))) (.nat 2)), (.div (.add (.atom (.ref 9 36)) (.atom (.ref 9 36))) (.nat 2)),
  (.div (.add (.atom (.ref 9 37)) (.atom (.ref 9 37))) (.nat 2)), (.mul (.atom (.ref 24 8)) (.atom (.ref 12 50))), (.mul (.atom (.ref 24 11)) (.atom (.ref 12 50))),
  (.mul (.atom (.ref 24 12)) (.atom (.ref 12 50))), (.mul (.atom (.ref 24 13)) (.atom (.ref 12 50))), (.mul (.atom (.ref 24 8)) (.atom (.ref 12 49))),
  (.mul (.atom (.ref 24 11)) (.atom (.ref 12 49)))]
def w32 : List Step := [
  (.mul (.atom (.ref 25 12)) (.atom (.ref 13 49))), (.mul (.atom (.ref 25 13)) (.atom (.ref 13 49))), (.mul (.atom (.ref 25 8)) (.atom (.ref 12 6))),
  (.mul (.atom (.ref 25 13)) (.atom (.ref 12 6))), (.div (.sub (.mul (.atom (.ref 13 38)) (.atom (.ref 13 57))) (.atom (.ref 13 55))) (.arg (.name .m))), (.div (.sub (.mul (.atom (.ref 13 37)) (.atom (.ref 13 61))) (.atom (.ref 13 60))) (.arg (.name .m))),
  (.div (.sub (.mul (.atom (.ref 13 40)) (.atom (.ref 12 0))) (.atom (.ref 13 63))) (.arg (.name .m))), (.div (.sub (.mul (.atom (.ref 13 37)) (.atom (.ref 13 56))) (.atom (.ref 13 55))) (.arg (.name .m))), (.add (.atom (.ref 10 40)) (.atom (.ref 10 41))),
  (.mul (.atom (.ref 10 40)) (.atom (.ref 10 41))), (.mul (.atom (.ref 29 27)) (.atom (.ref 13 34))), (.sub (.atom (.ref 9 2)) (.atom (.input 603))),
  (.neg (.atom (.ref 9 3))), (.sub (.atom (.ref 10 40)) (.div (.mul (.mul (.mul (.mul (.arg (.name .fac)) (.arg (.name .B))) (.atom (.ref 29 27))) (.atom (.ref 12 9))) (.atom (.ref 17 23))) (.arg (.name .b)))), (.sub (.arg (.name .Cu)) (.atom (.ref 9 2))),
  (.pow (.atom (.ref 9 2)) 2), (.mul (.atom (.ref 9 4)) (.atom (.ref 9 5))), (.div (.atom (.ref 9 7)) (.arg (.name .b))),
  (.sub (.atom (.ref 9 6)) (.atom (.ref 9 9))), (.sub (.atom (.ref 9 8)) (.atom (.ref 25 50))), (.sub (.atom (.ref 9 11)) (.arg (.name .awayMin))),
  (.mul (.atom (.ref 9 12)) (.div (.atom (.ref 29 42)) (.atom (.ref 25 56)))), (.div (.sub (.atom (.ref 31 28)) .zero) (.atom (.ref 9 13))), (.div (.sub (.add (.atom (.input 616)) (.atom (.ref 9 13))) .one) (.atom (.ref 9 13))),
  (.div (.sub (.mul .one (.atom (.input 615))) .zero) (.atom (.ref 9 14))), (.div (.sub (.add (.atom (.input 617)) (.atom (.ref 9 14))) .one) (.atom (.ref 9 14))), (.mul (.atom (.ref 9 15)) (.mul (.atom (.ref 31 29)) (.atom (.ref 13 2)))),
  (.mul (.atom (.ref 9 16)) (.mul (.atom (.ref 30 11)) (.atom (.ref 22 59)))), (.sub (.mul (.atom (.ref 31 29)) (.atom (.ref 22 28))) (.atom (.ref 13 1))), (.div (.atom (.ref 13 3)) (.atom (.ref 20 10))),
  (.div (.atom (.ref 13 4)) (.atom (.ref 20 10))), (.mul (.atom (.ref 9 16)) (.atom (.ref 13 13))), (.mul (.atom (.ref 9 16)) (.atom (.ref 13 15))),
  (.mul (.atom (.ref 13 7)) (.add .one (.atom (.ref 9 3)))), (.mul (.mul (.atom (.ref 25 62)) (.atom (.ref 13 7))) (.atom (.ref 9 2))), (.sub (.atom (.input 4)) (.mul (.atom (.ref 13 7)) (.atom (.ref 25 62)))),
  (.sub (.sub (.atom (.ref 13 50)) (.mul (.arg (.name .D)) (.atom (.ref 20 35)))) (.mul (.arg (.name .E)) (.atom (.ref 20 46)))), (.sub (.sub (.atom (.ref 12 6)) (.mul (.arg (.name .D)) (.atom (.ref 20 9)))) (.mul (.arg (.name .E)) (.atom (.ref 20 21)))), (.sub (.sub (.atom (.ref 13 50)) (.mul (.arg (.name .E)) (.atom (.ref 22 58)))) (.mul (.arg (.name .T1)) (.atom (.ref 21 14)))),
  (.sub (.sub (.atom (.ref 13 49)) (.mul (.arg (.name .E)) (.atom (.ref 22 54)))) (.mul (.arg (.name .T1)) (.atom (.ref 21 10)))), (.sub (.mul (.arg (.name .Cu)) (.atom (.ref 13 7))) (.atom (.input 602))), (.mul (.atom (.ref 29 27)) (.atom (.ref 9 18))),
  (.mul (.atom (.ref 29 27)) (.atom (.ref 9 19))), (.mul (.atom (.ref 29 27)) (.atom (.ref 9 20))), (.mul (.atom (.ref 9 16)) (.mul .one (.mul .one (.atom (.ref 30 20))))),
  (.mul (.atom (.ref 9 16)) (.mul .one (.mul .one (.atom (.ref 30 21))))), (.div (.sub (.mul (.atom (.ref 13 3)) (.atom (.input 614))) (.atom (.ref 9 26))) (.atom (.ref 9 13))), (.div (.sub (.mul (.atom (.ref 13 4)) (.atom (.input 614))) (.atom (.ref 9 27))) (.atom (.ref 9 13))),
  (.div (.sub (.mul (.atom (.ref 13 5)) (.atom (.input 614))) (.atom (.ref 9 28))) (.atom (.ref 9 13))), (.div (.sub (.mul (.atom (.ref 13 6)) (.atom (.input 614))) (.atom (.ref 9 29))) (.atom (.ref 9 13))), (.mul (.atom (.ref 13 7)) (.sub .one (.div (.atom (.ref 29 27)) (.atom (.ref 17 23))))),
  (.div (.sub (.mul (.mul (.arg (.name .b)) (.atom (.ref 13 7))) (.atom (.ref 9 2))) (.mul (.arg (.name .B)) (.atom (.input 772)))) (.atom (.ref 29 48))), (.mul (.arg (.name .D)) (.sub (.nat 0) (.atom (.ref 9 30)))), (.mul (.arg (.name .E)) (.sub (.nat 1) (.atom (.ref 9 30)))),
  (.mul (.atom (.ref 9 2)) .one), (.mul .one (.atom (.ref 9 2))), (.mul (.atom (.ref 9 2)) (.atom (.ref 9 2))),
  (.mul (.atom (.input 46)) (.atom (.ref 9 2))), (.mul (.atom (.ref 9 2)) (.atom (.input 46))), (.mul (.atom (.input 4)) (.atom (.ref 9 2))),
  (.mul (.atom (.ref 9 2)) (.atom (.input 4))), (.mul (.atom (.input 608)) (.atom (.ref 9 2))), (.mul (.atom (.ref 9 2)) (.atom (.input 608))),
  (.mul (.atom (.input 612)) (.atom (.ref 9 2)))]
def w33 : List Step := [
  (.mul (.atom (.ref 10 2)) (.atom (.input 612))), (.mul (.atom (.input 613)) (.atom (.ref 10 2))), (.mul (.atom (.ref 10 2)) (.atom (.input 613))),
  (.div (.add (.atom (.ref 10 31)) (.atom (.ref 10 31))) (.nat 2)), (.div (.add (.atom (.ref 10 40)) (.atom (.ref 10 40))) (.nat 2)), (.div (.add (.atom (.ref 10 42)) (.atom (.ref 10 42))) (.nat 2)),
  (.div (.add (.atom (.ref 10 54)) (.atom (.ref 10 54))) (.nat 2)), (.div (.add (.atom (.ref 10 63)) (.atom (.ref 10 63))) (.nat 2)), (.div (.add (.atom (.ref 9 1)) (.atom (.ref 9 1))) (.nat 2)),
  (.div (.add (.atom (.ref 9 9)) (.atom (.ref 9 9))) (.nat 2)), (.mul (.atom (.ref 26 5)) (.atom (.ref 9 17))), (.sub (.sub (.atom (.ref 14 49)) (.mul (.arg (.name .D)) (.atom (.ref 21 31)))) (.mul (.arg (.name .E)) (.atom (.ref 21 42)))),
  (.mul (.atom (.ref 26 5)) (.atom (.ref 9 21))), (.div (.add (.atom (.ref 9 26)) (.atom (.ref 9 26))) (.nat 2)), (.div (.add (.atom (.ref 9 35)) (.atom (.ref 9 35))) (.nat 2)),
  (.div (.add (.atom (.ref 9 37)) (.atom (.ref 9 37))) (.nat 2)), (.div (.add (.atom (.ref 9 49)) (.atom (.ref 9 49))) (.nat 2)), (.div (.add (.atom (.ref 9 58)) (.atom (.ref 9 58))) (.nat 2)),
  (.div (.add (.atom (.ref 9 60)) (.atom (.ref 9 60))) (.nat 2)), (.div (.add (.atom (.ref 8 4)) (.atom (.ref 8 4))) (.nat 2)), (.mul (.atom (.ref 26 5)) (.atom (.ref 8 12))),
  (.mul (.atom (.ref 26 5)) (.atom (.ref 8 16))), (.mul (.atom (.ref 26 5)) (.atom (.ref 14 0))), (.mul (.atom (.ref 26 8)) (.atom (.ref 14 0))),
  (.mul (.atom (.ref 26 13)) (.atom (.ref 14 0))), (.mul (.atom (.ref 25 17)) (.atom (.ref 14 0))), (.mul (.atom (.ref 25 26)) (.atom (.ref 14 0))),
  (.mul (.atom (.ref 25 36)) (.atom (.ref 14 0))), (.div (.add (.atom (.ref 8 22)) (.atom (.ref 8 22))) (.nat 2)), (.mul (.atom (.ref 26 5)) (.atom (.ref 14 1))),
  (.mul (.atom (.ref 26 8)) (.atom (.ref 14 1))), (.mul (.atom (.ref 26 13)) (.atom (.ref 14 1))), (.mul (.atom (.ref 25 17)) (.atom (.ref 14 1))),
  (.mul (.atom (.ref 25 26)) (.atom (.ref 14 1))), (.mul (.atom (.ref 25 36)) (.atom (.ref 14 1))), (.div (.add (.atom (.ref 8 41)) (.atom (.ref 8 41))) (.nat 2)),
  (.div (.add (.atom (.ref 8 60)) (.atom (.ref 8 60))) (.nat 2)), (.div (.add (.atom (.ref 8 62)) (.atom (.ref 8 62))) (.nat 2)), (.div (.add (.atom (.ref 7 1)) (.atom (.ref 7 1))) (.nat 2)),
  (.div (.add (.atom (.ref 7 2)) (.atom (.ref 7 2))) (.nat 2)), (.mul (.atom (.ref 26 5)) (.atom (.ref 14 16))), (.mul (.atom (.ref 26 6)) (.atom (.ref 14 16))),
  (.mul (.atom (.ref 26 7)) (.atom (.ref 14 16))), (.mul (.atom (.ref 26 8)) (.atom (.ref 14 16))), (.mul (.atom (.ref 26 9)) (.atom (.ref 14 16))),
  (.mul (.atom (.ref 26 10)) (.atom (.ref 14 16))), (.mul (.atom (.ref 26 11)) (.atom (.ref 14 16))), (.mul (.atom (.ref 26 12)) (.atom (.ref 14 16))),
  (.mul (.atom (.ref 26 13)) (.atom (.ref 14 16))), (.mul (.atom (.ref 25 17)) (.atom (.ref 14 16))), (.mul (.atom (.ref 25 18)) (.atom (.ref 14 16))),
  (.mul (.atom (.ref 25 19)) (.atom (.ref 14 16))), (.mul (.atom (.ref 25 20)) (.atom (.ref 14 16))), (.mul (.atom (.ref 25 21)) (.atom (.ref 14 16))),
  (.mul (.atom (.ref 25 22)) (.atom (.ref 14 16))), (.mul (.atom (.ref 25 23)) (.atom (.ref 14 16))), (.mul (.atom (.ref 25 26)) (.atom (.ref 14 16))),
  (.mul (.atom (.ref 25 27)) (.atom (.ref 14 16))), (.mul (.atom (.ref 31 10)) (.atom (.ref 14 16))), (.mul (.atom (.ref 25 28)) (.atom (.ref 14 16))),
  (.mul (.atom (.ref 25 29)) (.atom (.ref 14 16))), (.mul (.atom (.ref 25 30)) (.atom (.ref 14 16))), (.mul (.atom (.ref 25 31)) (.atom (.ref 14 16))),
  (.mul (.atom (.ref 25 34)) (.atom (.ref 14 16)))]

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeDefs03
