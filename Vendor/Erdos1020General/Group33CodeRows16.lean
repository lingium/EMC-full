module

public import Vendor.Erdos1020General.Group32CodeRows10

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/CodeRows16.lean -/
section FileCodeRows16
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr12014 : Term Entry := (.mul (.mul .one .one) (.atom entry339))
def expr12017 : Term Entry := (.mul (.mul .one .one) (.atom entry335))
def expr12019 : Term Entry := (.div (.add expr12017 expr12017) (.nat 2))
def expr12020 : Term Entry := (.mul (.mul .one .one) (.atom entry333))
def expr12022 : Term Entry := (.div (.add expr12020 expr12020) (.nat 2))
def expr12023 : Term Entry := (.mul (.mul .one .one) (.atom entry331))
def expr12029 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry346)) (.mul (.mul expr7851 .one) (.atom entry346))) (.nat 2))
def expr12030 : Term Entry := (.mul (.mul .one .one) (.atom entry346))
def expr12032 : Term Entry := (.div (.add expr12030 expr12030) (.nat 2))
def expr12058 : Term Entry := (.mul (.mul .one .one) (.atom entry344))
def expr12060 : Term Entry := (.div (.add expr12058 expr12058) (.nat 2))
def expr12064 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry344)) (.mul (.mul expr7851 .one) (.atom entry344))) (.nat 2))
def expr12066 : Term Entry := (.mul (.mul .one .one) (.atom entry345))
def expr12070 : Term Entry := (.mul (.mul .one .one) (.atom entry343))
def expr12072 : Term Entry := (.div (.add expr12070 expr12070) (.nat 2))
def expr12074 : Term Entry := (.mul (.mul .one .one) (.atom entry342))
def expr12076 : Term Entry := (.div (.add expr12074 expr12074) (.nat 2))
def expr12078 : Term Entry := (.mul (.mul .one .one) (.atom entry341))
def expr12086 : Term Entry := (.mul (.mul .one .one) (.atom entry348))
def expr12090 : Term Entry := (.mul (.mul .one .one) (.atom entry349))
def traceBlocks3120 : List (Term Entry) := [
  expr12013, (.div (.add expr12014 expr12014) (.nat 2)),
  expr12019, expr12022,
  (.div (.add expr12023 expr12023) (.nat 2)), expr12029,
  expr12032, expr12032,
  expr12029, (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry346)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry346))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry346)) (.mul (.mul (.atom entry416) .one) (.atom entry346))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry346)) (.mul (.mul (.atom entry1358) .one) (.atom entry346))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry346)) (.mul (.mul (.atom entry1353) .one) (.atom entry346))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry346)) (.mul (.mul (.atom entry1360) .one) (.atom entry346))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry346)) (.mul (.mul (.atom entry1361) .one) (.atom entry346))) (.nat 2)), expr12060,
  expr12064, (.div (.add expr12066 expr12066) (.nat 2)),
  expr12072, expr12076,
  (.div (.add expr12078 expr12078) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry348)) (.mul (.mul expr7851 .one) (.atom entry348))) (.nat 2)),
  (.div (.add expr12086 expr12086) (.nat 2)), (.div (.add expr12090 expr12090) (.nat 2))]
def expr12126 : Term Entry := (.mul (.mul .one .one) (.atom entry334))
def expr12130 : Term Entry := (.mul (.mul .one .one) (.atom entry332))
def expr12132 : Term Entry := (.div (.add expr12130 expr12130) (.nat 2))
def expr12134 : Term Entry := (.mul (.mul .one .one) (.atom entry330))
def expr12138 : Term Entry := (.mul (.mul .one .one) (.atom entry347))
def expr12143 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry314))
def traceBlocks3144 : List (Term Entry) := [
  expr12011, expr12013,
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry337)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry337))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry337)) (.mul (.mul (.atom entry416) .one) (.atom entry337))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry337)) (.mul (.mul (.atom entry1358) .one) (.atom entry337))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry337)) (.mul (.mul (.atom entry1353) .one) (.atom entry337))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry337)) (.mul (.mul (.atom entry1360) .one) (.atom entry337))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry337)) (.mul (.mul (.atom entry1361) .one) (.atom entry337))) (.nat 2)),
  expr12019, (.div (.add expr11963 expr11962) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry336)) (.mul (.mul .one .one) (.atom entry338))) (.nat 2)), (.div (.add expr12126 expr12126) (.nat 2)),
  expr12132, (.div (.add expr12134 expr12134) (.nat 2)),
  expr12064, expr12060,
  (.div (.add expr12138 expr12138) (.nat 2)), expr12072,
  expr11809, (.div (.add expr11811 expr11810) (.nat 2)),
  (.div (.add expr12143 expr12143) (.nat 2)), (.div (.add expr11819 expr11818) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry314)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry314))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry314)) (.mul expr1899 (.atom entry314))) (.nat 2))]
def traceBlocks3168 : List (Term Entry) := [
  (.div (.add expr11823 expr11822) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry314)) (.mul expr9326 (.atom entry314))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry314)) (.mul expr1943 (.atom entry314))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry314)) (.mul expr1947 (.atom entry314))) (.nat 2)),
  (.div (.add expr11831 expr11830) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry314)) (.mul expr9385 (.atom entry314))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry314)) (.mul expr9397 (.atom entry314))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry314)) (.mul expr9403 (.atom entry314))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry314)) (.mul expr9413 (.atom entry314))) (.nat 2)), (.div (.add expr11835 expr11834) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry314)) (.mul expr9425 (.atom entry314))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry314)) (.mul expr9437 (.atom entry314))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry314)) (.mul expr9443 (.atom entry314))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry314)) (.mul expr9455 (.atom entry314))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry314)) (.mul expr9459 (.atom entry314))) (.nat 2)), expr11841,
  expr11845, (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry312)) (.mul (.mul (.atom entry416) .one) (.atom entry312))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry312)) (.mul (.mul (.atom entry1358) .one) (.atom entry312))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry312)) (.mul (.mul (.atom entry1360) .one) (.atom entry312))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry312)) (.mul (.mul (.atom entry1361) .one) (.atom entry312))) (.nat 2)), expr11853,
  expr12022, (.div (.add expr11968 expr11967) (.nat 2))]
def expr12243 : Term Entry := (.sub (.sub (.atom entry1149) (.mul (.arg (.name .D)) (.atom entry302))) (.mul (.arg (.name .E)) (.atom entry325)))
def expr12244 : Term Entry := (.mul (.mul .one .one) expr12243)
def expr12251 : Term Entry := (.mul (.mul expr7851 expr7851) expr12243)
def traceBlocks3192 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry333)) (.mul (.mul (.atom entry416) .one) (.atom entry333))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry333)) (.mul (.mul (.atom entry1358) .one) (.atom entry333))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry333)) (.mul (.mul (.atom entry1360) .one) (.atom entry333))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry333)) (.mul (.mul (.atom entry1361) .one) (.atom entry333))) (.nat 2)),
  expr12132, expr12076,
  (.div (.add expr12244 expr12244) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) expr12243) (.mul (.mul .one expr7851) expr12243)) (.nat 2)),
  (.div (.add expr12251 expr12251) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) expr12243) (.mul (.mul .one (.pow expr7851 2)) expr12243)) (.nat 2)),
  (.div (.add (.mul expr9291 expr12243) (.mul expr9293 expr12243)) (.nat 2)), (.div (.add (.mul expr9297 expr12243) (.mul expr9297 expr12243)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) expr12243) (.mul (.mul .one (.atom entry416)) expr12243)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) expr12243) (.mul (.mul expr7851 (.atom entry416)) expr12243)) (.nat 2)),
  (.div (.add (.mul expr9311 expr12243) (.mul expr9313 expr12243)) (.nat 2)), (.div (.add (.mul expr1899 expr12243) (.mul expr1899 expr12243)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) expr12243) (.mul (.mul .one (.atom entry1358)) expr12243)) (.nat 2)), (.div (.add (.mul expr9324 expr12243) (.mul expr9326 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9330 expr12243) (.mul expr9332 expr12243)) (.nat 2)), (.div (.add (.mul expr1941 expr12243) (.mul expr1943 expr12243)) (.nat 2)),
  (.div (.add (.mul expr1947 expr12243) (.mul expr1947 expr12243)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) expr12243) (.mul (.mul .one (.atom entry1353)) expr12243)) (.nat 2)),
  (.div (.add (.mul expr9349 expr12243) (.mul expr9351 expr12243)) (.nat 2)), (.div (.add (.mul expr9355 expr12243) (.mul expr9357 expr12243)) (.nat 2))]
def expr12383 : Term Entry := (.sub (.sub (.atom entry1102) (.mul (.arg (.name .D)) (.atom entry297))) (.mul (.arg (.name .E)) (.atom entry320)))
def expr12384 : Term Entry := (.mul (.mul .one .one) expr12383)
def expr12387 : Term Entry := (.mul (.mul .one expr7851) expr12383)
def expr12388 : Term Entry := (.mul (.mul expr7851 .one) expr12383)
def traceBlocks3216 : List (Term Entry) := [
  (.div (.add (.mul expr9361 expr12243) (.mul expr9363 expr12243)) (.nat 2)), (.div (.add (.mul expr9367 expr12243) (.mul expr9369 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9373 expr12243) (.mul expr9373 expr12243)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1360) .one) expr12243) (.mul (.mul .one (.atom entry1360)) expr12243)) (.nat 2)),
  (.div (.add (.mul expr9383 expr12243) (.mul expr9385 expr12243)) (.nat 2)), (.div (.add (.mul expr9389 expr12243) (.mul expr9391 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9395 expr12243) (.mul expr9397 expr12243)) (.nat 2)), (.div (.add (.mul expr9401 expr12243) (.mul expr9403 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9407 expr12243) (.mul expr9409 expr12243)) (.nat 2)), (.div (.add (.mul expr9413 expr12243) (.mul expr9413 expr12243)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1361) .one) expr12243) (.mul (.mul .one (.atom entry1361)) expr12243)) (.nat 2)), (.div (.add (.mul expr9423 expr12243) (.mul expr9425 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9429 expr12243) (.mul expr9431 expr12243)) (.nat 2)), (.div (.add (.mul expr9435 expr12243) (.mul expr9437 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9441 expr12243) (.mul expr9443 expr12243)) (.nat 2)), (.div (.add (.mul expr9447 expr12243) (.mul expr9449 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9453 expr12243) (.mul expr9455 expr12243)) (.nat 2)), (.div (.add (.mul expr9459 expr12243) (.mul expr9459 expr12243)) (.nat 2)),
  (.div (.add expr12384 expr12384) (.nat 2)), (.div (.add expr12387 expr12388) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr12383) (.mul (.mul (.pow expr7851 2) .one) expr12383)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr12383) (.mul (.mul (.atom entry416) .one) expr12383)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr12383) (.mul (.mul (.atom entry1358) .one) expr12383)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr12383) (.mul (.mul (.atom entry1353) .one) expr12383)) (.nat 2))]
def expr12418 : Term Entry := (.sub (.sub (.atom entry1076) (.mul (.arg (.name .D)) (.atom entry295))) (.mul (.arg (.name .E)) (.atom entry318)))
def expr12419 : Term Entry := (.mul (.mul .one .one) expr12418)
def expr12421 : Term Entry := (.div (.add expr12419 expr12419) (.nat 2))
def expr12424 : Term Entry := (.mul (.mul expr7851 expr7851) expr12383)
def expr12451 : Term Entry := (.mul (.mul expr7851 .one) expr12418)
def expr12452 : Term Entry := (.mul (.mul .one expr7851) expr12418)
def expr12455 : Term Entry := (.mul (.mul expr7851 expr7851) expr12418)
def expr12461 : Term Entry := (.sub (.sub (.atom entry1124) (.mul (.arg (.name .D)) (.atom entry301))) (.mul (.arg (.name .E)) (.atom entry324)))
def expr12462 : Term Entry := (.mul (.mul .one .one) expr12461)
def expr12496 : Term Entry := (.sub (.sub (.atom entry1109) (.mul (.arg (.name .D)) (.atom entry299))) (.mul (.arg (.name .E)) (.atom entry322)))
def expr12501 : Term Entry := (.sub (.sub (.atom entry1088) (.mul (.arg (.name .D)) (.atom entry296))) (.mul (.arg (.name .E)) (.atom entry319)))
def expr12513 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1121) (.mul (.arg (.name .D)) (.atom entry300))) (.mul (.arg (.name .E)) (.atom entry323))))
def traceBlocks3240 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr12383) (.mul (.mul (.atom entry1360) .one) expr12383)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr12383) (.mul (.mul (.atom entry1361) .one) expr12383)) (.nat 2)),
  expr12421, (.div (.add expr12388 expr12387) (.nat 2)),
  (.div (.add expr12424 expr12424) (.nat 2)), (.div (.add (.mul expr9293 expr12383) (.mul expr9291 expr12383)) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr12383) (.mul (.mul (.atom entry416) expr7851) expr12383)) (.nat 2)), (.div (.add (.mul expr9326 expr12383) (.mul expr9324 expr12383)) (.nat 2)),
  (.div (.add (.mul expr9351 expr12383) (.mul expr9349 expr12383)) (.nat 2)), (.div (.add (.mul expr9385 expr12383) (.mul expr9383 expr12383)) (.nat 2)),
  (.div (.add (.mul expr9425 expr12383) (.mul expr9423 expr12383)) (.nat 2)), (.div (.add expr12451 expr12452) (.nat 2)),
  (.div (.add expr12455 expr12455) (.nat 2)), (.div (.add expr12462 expr12462) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr12461) (.mul (.mul expr7851 .one) expr12461)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr12461) (.mul (.mul (.pow expr7851 2) .one) expr12461)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr12461) (.mul (.mul (.atom entry416) .one) expr12461)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr12461) (.mul (.mul (.atom entry1358) .one) expr12461)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr12461) (.mul (.mul (.atom entry1353) .one) expr12461)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr12461) (.mul (.mul (.atom entry1360) .one) expr12461)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr12461) (.mul (.mul (.atom entry1361) .one) expr12461)) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr12496) (.mul (.mul .one .one) expr12501)) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr12496) (.mul (.mul expr7851 .one) expr12501)) (.nat 2)), (.div (.add expr12513 expr12513) (.nat 2))]
def expr12545 : Term Entry := (.sub (.sub (.atom entry1061) (.mul (.arg (.name .D)) (.atom entry293))) (.mul (.arg (.name .E)) (.atom entry316)))
def expr12546 : Term Entry := (.mul (.mul .one .one) expr12545)
def expr12569 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1056) (.mul (.arg (.name .D)) (.atom entry292))) (.mul (.arg (.name .E)) (.atom entry315))))
def expr12605 : Term Entry := (.sub (.sub (.atom entry1037) (.mul (.arg (.name .D)) (.atom entry289))) (.mul (.arg (.name .E)) (.atom entry312)))
def expr12606 : Term Entry := (.mul (.mul .one .one) expr12605)
def expr12617 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1041) (.mul (.arg (.name .D)) (.atom entry290))) (.mul (.arg (.name .E)) (.atom entry313))))
def expr12624 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1034) (.mul (.arg (.name .D)) (.atom entry288))) (.mul (.arg (.name .E)) (.atom entry311))))
def traceBlocks3264 : List (Term Entry) := [
  expr12421, (.div (.add expr12452 expr12451) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr12418) (.mul (.mul (.pow expr7851 2) .one) expr12418)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr12418) (.mul (.mul (.atom entry416) .one) expr12418)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr12418) (.mul (.mul (.atom entry1358) .one) expr12418)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr12418) (.mul (.mul (.atom entry1353) .one) expr12418)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr12418) (.mul (.mul (.atom entry1360) .one) expr12418)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr12418) (.mul (.mul (.atom entry1361) .one) expr12418)) (.nat 2)),
  (.div (.add expr12546 expr12546) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr12545) (.mul (.mul expr7851 .one) expr12545)) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry1073) (.mul (.arg (.name .D)) (.atom entry294))) (.mul (.arg (.name .E)) (.atom entry317)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry1106) (.mul (.arg (.name .D)) (.atom entry298))) (.mul (.arg (.name .E)) (.atom entry321))))) (.nat 2)), (.div (.add expr12569 expr12569) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) expr8491) (.mul (.mul .one .one) expr8491)) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr8491) (.mul (.mul expr7851 .one) expr8491)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr8491) (.mul (.mul (.pow expr7851 2) .one) expr8491)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr8491) (.mul (.mul (.atom entry416) .one) expr8491)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr8491) (.mul (.mul (.atom entry1358) .one) expr8491)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr8491) (.mul (.mul (.atom entry1353) .one) expr8491)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr8491) (.mul (.mul (.atom entry1360) .one) expr8491)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr8491) (.mul (.mul (.atom entry1361) .one) expr8491)) (.nat 2)),
  (.div (.add expr12606 expr12606) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr12605) (.mul (.mul expr7851 .one) expr12605)) (.nat 2)),
  (.div (.add expr12617 expr12617) (.nat 2)), (.div (.add expr12624 expr12624) (.nat 2))]
def expr12631 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1153) (.mul (.arg (.name .D)) (.atom entry306))) (.mul (.arg (.name .E)) (.atom entry329))))
def expr12637 : Term Entry := (.sub (.sub (.atom entry1030) (.mul (.arg (.name .D)) (.atom entry287))) (.mul (.arg (.name .E)) (.atom entry310)))
def expr12638 : Term Entry := (.mul (.mul .one .one) expr12637)
def expr12672 : Term Entry := (.sub (.sub (.atom entry1023) (.mul (.arg (.name .D)) (.atom entry285))) (.mul (.arg (.name .E)) (.atom entry308)))
def expr12673 : Term Entry := (.mul (.mul .one .one) expr12672)
def expr12684 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1027) (.mul (.arg (.name .D)) (.atom entry286))) (.mul (.arg (.name .E)) (.atom entry309))))
def expr12691 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1020) (.mul (.arg (.name .D)) (.atom entry284))) (.mul (.arg (.name .E)) (.atom entry307))))
def expr12710 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1150) (.mul (.arg (.name .D)) (.atom entry303))) (.mul (.arg (.name .E)) (.atom entry326))))
def expr12714 : Term Entry := (.mul (.mul .one .one) (.atom entry21))
def expr12721 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry21))
def traceBlocks3288 : List (Term Entry) := [
  (.div (.add expr12631 expr12631) (.nat 2)), (.div (.add expr12638 expr12638) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr12637) (.mul (.mul expr7851 .one) expr12637)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr12637) (.mul (.mul (.pow expr7851 2) .one) expr12637)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr12637) (.mul (.mul (.atom entry416) .one) expr12637)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr12637) (.mul (.mul (.atom entry1358) .one) expr12637)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr12637) (.mul (.mul (.atom entry1353) .one) expr12637)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr12637) (.mul (.mul (.atom entry1360) .one) expr12637)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr12637) (.mul (.mul (.atom entry1361) .one) expr12637)) (.nat 2)), (.div (.add expr12673 expr12673) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr12672) (.mul (.mul expr7851 .one) expr12672)) (.nat 2)), (.div (.add expr12684 expr12684) (.nat 2)),
  (.div (.add expr12691 expr12691) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry1151) (.mul (.arg (.name .D)) (.atom entry304))) (.mul (.arg (.name .E)) (.atom entry327)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry1152) (.mul (.arg (.name .D)) (.atom entry305))) (.mul (.arg (.name .E)) (.atom entry328))))) (.nat 2)),
  (.div (.add expr12710 expr12710) (.nat 2)), (.div (.add expr12714 expr12714) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry21)) (.mul (.mul .one expr7851) (.atom entry21))) (.nat 2)), (.div (.add expr12721 expr12721) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry21)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9291 (.atom entry21)) (.mul expr9293 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9297 (.atom entry21)) (.mul expr9297 (.atom entry21))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry21)) (.mul (.mul .one (.atom entry416)) (.atom entry21))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry21)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9311 (.atom entry21)) (.mul expr9313 (.atom entry21))) (.nat 2))]
def traceBlocks3312 : List (Term Entry) := [
  (.div (.add (.mul expr1899 (.atom entry21)) (.mul expr1899 (.atom entry21))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry21)) (.mul (.mul .one (.atom entry1358)) (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry21)) (.mul expr9326 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9330 (.atom entry21)) (.mul expr9332 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry21)) (.mul expr1943 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry21)) (.mul expr1947 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry21)) (.mul (.mul .one (.atom entry1353)) (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9349 (.atom entry21)) (.mul expr9351 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9355 (.atom entry21)) (.mul expr9357 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9361 (.atom entry21)) (.mul expr9363 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9367 (.atom entry21)) (.mul expr9369 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9373 (.atom entry21)) (.mul expr9373 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry21)) (.mul (.mul .one (.atom entry1360)) (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry21)) (.mul expr9385 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9389 (.atom entry21)) (.mul expr9391 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry21)) (.mul expr9397 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry21)) (.mul expr9403 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9407 (.atom entry21)) (.mul expr9409 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry21)) (.mul expr9413 (.atom entry21))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry21)) (.mul (.mul .one (.atom entry1361)) (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry21)) (.mul expr9425 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9429 (.atom entry21)) (.mul expr9431 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry21)) (.mul expr9437 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry21)) (.mul expr9443 (.atom entry21))) (.nat 2))]
def expr12851 : Term Entry := (.mul (.mul .one .one) (.atom entry14))
def expr12854 : Term Entry := (.mul (.mul .one expr7851) (.atom entry14))
def expr12855 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry14))
def expr12883 : Term Entry := (.mul (.mul .one .one) (.atom entry12))
def expr12885 : Term Entry := (.div (.add expr12883 expr12883) (.nat 2))
def expr12888 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry14))
def expr12915 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry12))
def expr12916 : Term Entry := (.mul (.mul .one expr7851) (.atom entry12))
def expr12919 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry12))
def expr12923 : Term Entry := (.mul (.mul .one .one) (.atom entry18))
def traceBlocks3336 : List (Term Entry) := [
  (.div (.add (.mul expr9447 (.atom entry21)) (.mul expr9449 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry21)) (.mul expr9455 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry21)) (.mul expr9459 (.atom entry21))) (.nat 2)), (.div (.add expr12851 expr12851) (.nat 2)),
  (.div (.add expr12854 expr12855) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry14)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry14))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry14)) (.mul (.mul (.atom entry416) .one) (.atom entry14))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry14)) (.mul (.mul (.atom entry1358) .one) (.atom entry14))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry14)) (.mul (.mul (.atom entry1353) .one) (.atom entry14))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry14)) (.mul (.mul (.atom entry1360) .one) (.atom entry14))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry14)) (.mul (.mul (.atom entry1361) .one) (.atom entry14))) (.nat 2)), expr12885,
  (.div (.add expr12855 expr12854) (.nat 2)), (.div (.add expr12888 expr12888) (.nat 2)),
  (.div (.add (.mul expr9293 (.atom entry14)) (.mul expr9291 (.atom entry14))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry14)) (.mul (.mul (.atom entry416) expr7851) (.atom entry14))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry14)) (.mul expr9324 (.atom entry14))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry14)) (.mul expr9349 (.atom entry14))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry14)) (.mul expr9383 (.atom entry14))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry14)) (.mul expr9423 (.atom entry14))) (.nat 2)),
  (.div (.add expr12915 expr12916) (.nat 2)), (.div (.add expr12919 expr12919) (.nat 2)),
  (.div (.add expr12923 expr12923) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry18)) (.mul (.mul expr7851 .one) (.atom entry18))) (.nat 2))]
def expr12965 : Term Entry := (.mul (.mul .one .one) (.atom entry17))
def expr12995 : Term Entry := (.mul (.mul .one .one) (.atom entry10))
def expr13009 : Term Entry := (.mul (.mul .one .one) (.atom entry9))
def expr13013 : Term Entry := (.mul (.mul .one .one) (.atom entry8))
def traceBlocks3360 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry18)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry18))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry18)) (.mul (.mul (.atom entry416) .one) (.atom entry18))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry18)) (.mul (.mul (.atom entry1358) .one) (.atom entry18))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry18)) (.mul (.mul (.atom entry1353) .one) (.atom entry18))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry18)) (.mul (.mul (.atom entry1360) .one) (.atom entry18))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry18)) (.mul (.mul (.atom entry1361) .one) (.atom entry18))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry16)) (.mul (.mul .one .one) (.atom entry13))) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry16)) (.mul (.mul expr7851 .one) (.atom entry13))) (.nat 2)),
  (.div (.add expr12965 expr12965) (.nat 2)), expr12885,
  (.div (.add expr12916 expr12915) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry12)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry12))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry12)) (.mul (.mul (.atom entry416) .one) (.atom entry12))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry12)) (.mul (.mul (.atom entry1358) .one) (.atom entry12))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry12)) (.mul (.mul (.atom entry1353) .one) (.atom entry12))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry12)) (.mul (.mul (.atom entry1360) .one) (.atom entry12))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry12)) (.mul (.mul (.atom entry1361) .one) (.atom entry12))) (.nat 2)), (.div (.add expr12995 expr12995) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry10)) (.mul (.mul expr7851 .one) (.atom entry10))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry11)) (.mul (.mul .one .one) (.atom entry15))) (.nat 2)),
  (.div (.add expr13009 expr13009) (.nat 2)), (.div (.add expr13013 expr13013) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry8)) (.mul (.mul expr7851 .one) (.atom entry8))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry8)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry8))) (.nat 2))]
def expr13045 : Term Entry := (.mul (.mul .one .one) (.atom entry6))
def expr13053 : Term Entry := (.mul (.mul .one .one) (.atom entry7))
def expr13057 : Term Entry := (.mul (.mul .one .one) (.atom entry5))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows16

/- Erdos1020General/CodeRows17.lean -/
section FileCodeRows17
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr13061 : Term Entry := (.mul (.mul .one .one) (.atom entry25))
def expr13065 : Term Entry := (.mul (.mul .one .one) (.atom entry4))
def expr13097 : Term Entry := (.mul (.mul .one .one) (.atom entry2))
def expr13105 : Term Entry := (.mul (.mul .one .one) (.atom entry3))
def expr13109 : Term Entry := (.mul (.mul .one .one) (.atom entry1))
def expr13119 : Term Entry := (.mul (.mul .one .one) (.atom entry22))
def traceBlocks3384 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry8)) (.mul (.mul (.atom entry416) .one) (.atom entry8))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry8)) (.mul (.mul (.atom entry1358) .one) (.atom entry8))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry8)) (.mul (.mul (.atom entry1353) .one) (.atom entry8))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry8)) (.mul (.mul (.atom entry1360) .one) (.atom entry8))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry8)) (.mul (.mul (.atom entry1361) .one) (.atom entry8))) (.nat 2)), (.div (.add expr13045 expr13045) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry6)) (.mul (.mul expr7851 .one) (.atom entry6))) (.nat 2)), (.div (.add expr13053 expr13053) (.nat 2)),
  (.div (.add expr13057 expr13057) (.nat 2)), (.div (.add expr13061 expr13061) (.nat 2)),
  (.div (.add expr13065 expr13065) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry4)) (.mul (.mul expr7851 .one) (.atom entry4))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry4)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry4))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry4)) (.mul (.mul (.atom entry416) .one) (.atom entry4))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry4)) (.mul (.mul (.atom entry1358) .one) (.atom entry4))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry4)) (.mul (.mul (.atom entry1353) .one) (.atom entry4))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry4)) (.mul (.mul (.atom entry1360) .one) (.atom entry4))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry4)) (.mul (.mul (.atom entry1361) .one) (.atom entry4))) (.nat 2)),
  (.div (.add expr13097 expr13097) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry2)) (.mul (.mul expr7851 .one) (.atom entry2))) (.nat 2)),
  (.div (.add expr13105 expr13105) (.nat 2)), (.div (.add expr13109 expr13109) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry23)) (.mul (.mul .one .one) (.atom entry24))) (.nat 2)), (.div (.add expr13119 expr13119) (.nat 2))]
def expr13122 : Term Entry := (.mul (.mul .one .one) (.atom entry47))
def expr13129 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry47))
def traceBlocks3408 : List (Term Entry) := [
  (.div (.add expr13122 expr13122) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry47)) (.mul (.mul .one expr7851) (.atom entry47))) (.nat 2)),
  (.div (.add expr13129 expr13129) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry47)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9291 (.atom entry47)) (.mul expr9293 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9297 (.atom entry47)) (.mul expr9297 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry47)) (.mul (.mul .one (.atom entry416)) (.atom entry47))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry47)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9311 (.atom entry47)) (.mul expr9313 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry47)) (.mul expr1899 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry47)) (.mul (.mul .one (.atom entry1358)) (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry47)) (.mul expr9326 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9330 (.atom entry47)) (.mul expr9332 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry47)) (.mul expr1943 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry47)) (.mul expr1947 (.atom entry47))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry47)) (.mul (.mul .one (.atom entry1353)) (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9349 (.atom entry47)) (.mul expr9351 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9355 (.atom entry47)) (.mul expr9357 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9361 (.atom entry47)) (.mul expr9363 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9367 (.atom entry47)) (.mul expr9369 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9373 (.atom entry47)) (.mul expr9373 (.atom entry47))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry47)) (.mul (.mul .one (.atom entry1360)) (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9383 (.atom entry47)) (.mul expr9385 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9389 (.atom entry47)) (.mul expr9391 (.atom entry47))) (.nat 2))]
def expr13258 : Term Entry := (.mul (.mul .one .one) (.atom entry40))
def expr13261 : Term Entry := (.mul (.mul .one expr7851) (.atom entry40))
def expr13262 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry40))
def expr13290 : Term Entry := (.mul (.mul .one .one) (.atom entry38))
def expr13292 : Term Entry := (.div (.add expr13290 expr13290) (.nat 2))
def expr13295 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry40))
def traceBlocks3432 : List (Term Entry) := [
  (.div (.add (.mul expr9395 (.atom entry47)) (.mul expr9397 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry47)) (.mul expr9403 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9407 (.atom entry47)) (.mul expr9409 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry47)) (.mul expr9413 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry47)) (.mul (.mul .one (.atom entry1361)) (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry47)) (.mul expr9425 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9429 (.atom entry47)) (.mul expr9431 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry47)) (.mul expr9437 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry47)) (.mul expr9443 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9447 (.atom entry47)) (.mul expr9449 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry47)) (.mul expr9455 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry47)) (.mul expr9459 (.atom entry47))) (.nat 2)),
  (.div (.add expr13258 expr13258) (.nat 2)), (.div (.add expr13261 expr13262) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry40)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry40))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry40)) (.mul (.mul (.atom entry416) .one) (.atom entry40))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry40)) (.mul (.mul (.atom entry1358) .one) (.atom entry40))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry40)) (.mul (.mul (.atom entry1353) .one) (.atom entry40))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry40)) (.mul (.mul (.atom entry1360) .one) (.atom entry40))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry40)) (.mul (.mul (.atom entry1361) .one) (.atom entry40))) (.nat 2)),
  expr13292, (.div (.add expr13262 expr13261) (.nat 2)),
  (.div (.add expr13295 expr13295) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry40)) (.mul expr9291 (.atom entry40))) (.nat 2))]
def expr13322 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry38))
def expr13323 : Term Entry := (.mul (.mul .one expr7851) (.atom entry38))
def expr13326 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry38))
def expr13329 : Term Entry := (.mul (.mul .one .one) (.atom entry44))
def expr13371 : Term Entry := (.mul (.mul .one .one) (.atom entry43))
def traceBlocks3456 : List (Term Entry) := [
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry40)) (.mul (.mul (.atom entry416) expr7851) (.atom entry40))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry40)) (.mul expr9324 (.atom entry40))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry40)) (.mul expr9349 (.atom entry40))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry40)) (.mul expr9383 (.atom entry40))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry40)) (.mul expr9423 (.atom entry40))) (.nat 2)), (.div (.add expr13322 expr13323) (.nat 2)),
  (.div (.add expr13326 expr13326) (.nat 2)), (.div (.add expr13329 expr13329) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry44)) (.mul (.mul expr7851 .one) (.atom entry44))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry44)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry44))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry44)) (.mul (.mul (.atom entry416) .one) (.atom entry44))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry44)) (.mul (.mul (.atom entry1358) .one) (.atom entry44))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry44)) (.mul (.mul (.atom entry1353) .one) (.atom entry44))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry44)) (.mul (.mul (.atom entry1360) .one) (.atom entry44))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry44)) (.mul (.mul (.atom entry1361) .one) (.atom entry44))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry42)) (.mul (.mul .one .one) (.atom entry39))) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry42)) (.mul (.mul expr7851 .one) (.atom entry39))) (.nat 2)), (.div (.add expr13371 expr13371) (.nat 2)),
  expr13292, (.div (.add expr13323 expr13322) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry38)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry38))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry38)) (.mul (.mul (.atom entry416) .one) (.atom entry38))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry38)) (.mul (.mul (.atom entry1358) .one) (.atom entry38))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry38)) (.mul (.mul (.atom entry1353) .one) (.atom entry38))) (.nat 2))]
def expr13401 : Term Entry := (.mul (.mul .one .one) (.atom entry36))
def expr13415 : Term Entry := (.mul (.mul .one .one) (.atom entry35))
def expr13419 : Term Entry := (.mul (.mul .one .one) (.atom entry33))
def expr13451 : Term Entry := (.mul (.mul .one .one) (.atom entry31))
def expr13459 : Term Entry := (.mul (.mul .one .one) (.atom entry32))
def expr13463 : Term Entry := (.mul (.mul .one .one) (.atom entry30))
def expr13467 : Term Entry := (.mul (.mul .one .one) (.atom entry51))
def expr13471 : Term Entry := (.mul (.mul .one .one) (.atom entry29))
def traceBlocks3480 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry38)) (.mul (.mul (.atom entry1360) .one) (.atom entry38))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry38)) (.mul (.mul (.atom entry1361) .one) (.atom entry38))) (.nat 2)),
  (.div (.add expr13401 expr13401) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry36)) (.mul (.mul expr7851 .one) (.atom entry36))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry37)) (.mul (.mul .one .one) (.atom entry41))) (.nat 2)), (.div (.add expr13415 expr13415) (.nat 2)),
  (.div (.add expr13419 expr13419) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry33)) (.mul (.mul expr7851 .one) (.atom entry33))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry33)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry33))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry33)) (.mul (.mul (.atom entry416) .one) (.atom entry33))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry33)) (.mul (.mul (.atom entry1358) .one) (.atom entry33))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry33)) (.mul (.mul (.atom entry1353) .one) (.atom entry33))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry33)) (.mul (.mul (.atom entry1360) .one) (.atom entry33))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry33)) (.mul (.mul (.atom entry1361) .one) (.atom entry33))) (.nat 2)),
  (.div (.add expr13451 expr13451) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry31)) (.mul (.mul expr7851 .one) (.atom entry31))) (.nat 2)),
  (.div (.add expr13459 expr13459) (.nat 2)), (.div (.add expr13463 expr13463) (.nat 2)),
  (.div (.add expr13467 expr13467) (.nat 2)), (.div (.add expr13471 expr13471) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry29)) (.mul (.mul expr7851 .one) (.atom entry29))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry29)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry29))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry29)) (.mul (.mul (.atom entry416) .one) (.atom entry29))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry29)) (.mul (.mul (.atom entry1358) .one) (.atom entry29))) (.nat 2))]
def expr13503 : Term Entry := (.mul (.mul .one .one) (.atom entry27))
def expr13511 : Term Entry := (.mul (.mul .one .one) (.atom entry28))
def expr13515 : Term Entry := (.mul (.mul .one .one) (.atom entry26))
def expr13525 : Term Entry := (.mul (.mul .one .one) (.atom entry48))
def expr13528 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry62))
def expr13529 : Term Entry := (.mul (.mul .one expr7851) (.atom entry62))
def expr13532 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry62))
def expr13560 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry59))
def expr13561 : Term Entry := (.mul (.mul .one expr7851) (.atom entry59))
def expr13564 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry59))
def expr13573 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry57))
def expr13574 : Term Entry := (.mul (.mul .one expr7851) (.atom entry57))
def expr13587 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry68))
def traceBlocks3504 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry29)) (.mul (.mul (.atom entry1353) .one) (.atom entry29))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry29)) (.mul (.mul (.atom entry1360) .one) (.atom entry29))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry29)) (.mul (.mul (.atom entry1361) .one) (.atom entry29))) (.nat 2)), (.div (.add expr13503 expr13503) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry27)) (.mul (.mul expr7851 .one) (.atom entry27))) (.nat 2)), (.div (.add expr13511 expr13511) (.nat 2)),
  (.div (.add expr13515 expr13515) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry49)) (.mul (.mul .one .one) (.atom entry50))) (.nat 2)),
  (.div (.add expr13525 expr13525) (.nat 2)), (.div (.add expr13528 expr13529) (.nat 2)),
  (.div (.add expr13532 expr13532) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry62)) (.mul expr9291 (.atom entry62))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry62)) (.mul (.mul (.atom entry416) expr7851) (.atom entry62))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry62)) (.mul expr9324 (.atom entry62))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry62)) (.mul expr9349 (.atom entry62))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry62)) (.mul expr9383 (.atom entry62))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry62)) (.mul expr9423 (.atom entry62))) (.nat 2)), (.div (.add expr13560 expr13561) (.nat 2)),
  (.div (.add expr13564 expr13564) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry61)) (.mul (.mul .one expr7851) (.atom entry61))) (.nat 2)),
  (.div (.add expr13573 expr13574) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry55)) (.mul (.mul .one expr7851) (.atom entry55))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry53)) (.mul (.mul .one expr7851) (.atom entry53))) (.nat 2)), (.div (.add expr13587 expr13587) (.nat 2))]
def expr13590 : Term Entry := (.mul (.mul .one .one) (.atom entry62))
def expr13619 : Term Entry := (.mul (.mul .one .one) (.atom entry59))
def expr13621 : Term Entry := (.div (.add expr13619 expr13619) (.nat 2))
def expr13623 : Term Entry := (.div (.add expr13561 expr13560) (.nat 2))
def expr13624 : Term Entry := (.mul (.mul .one .one) (.atom entry61))
def expr13627 : Term Entry := (.mul (.mul .one .one) (.atom entry57))
def expr13629 : Term Entry := (.div (.add expr13627 expr13627) (.nat 2))
def expr13630 : Term Entry := (.mul (.mul .one .one) (.atom entry55))
def expr13633 : Term Entry := (.mul (.mul .one .one) (.atom entry53))
def expr13639 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry68)) (.mul (.mul expr7851 .one) (.atom entry68))) (.nat 2))
def expr13640 : Term Entry := (.mul (.mul .one .one) (.atom entry68))
def expr13642 : Term Entry := (.div (.add expr13640 expr13640) (.nat 2))
def traceBlocks3528 : List (Term Entry) := [
  (.div (.add expr13590 expr13590) (.nat 2)), (.div (.add expr13529 expr13528) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry62)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry62))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry62)) (.mul (.mul (.atom entry416) .one) (.atom entry62))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry62)) (.mul (.mul (.atom entry1358) .one) (.atom entry62))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry62)) (.mul (.mul (.atom entry1353) .one) (.atom entry62))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry62)) (.mul (.mul (.atom entry1360) .one) (.atom entry62))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry62)) (.mul (.mul (.atom entry1361) .one) (.atom entry62))) (.nat 2)),
  expr13621, expr13623,
  (.div (.add expr13624 expr13624) (.nat 2)), expr13629,
  (.div (.add expr13630 expr13630) (.nat 2)), (.div (.add expr13633 expr13633) (.nat 2)),
  expr13639, expr13642,
  expr13642, expr13639,
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry68)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry68))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry68)) (.mul (.mul (.atom entry416) .one) (.atom entry68))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry68)) (.mul (.mul (.atom entry1358) .one) (.atom entry68))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry68)) (.mul (.mul (.atom entry1353) .one) (.atom entry68))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry68)) (.mul (.mul (.atom entry1360) .one) (.atom entry68))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry68)) (.mul (.mul (.atom entry1361) .one) (.atom entry68))) (.nat 2))]
def expr13668 : Term Entry := (.mul (.mul .one .one) (.atom entry66))
def expr13670 : Term Entry := (.div (.add expr13668 expr13668) (.nat 2))
def expr13674 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry66)) (.mul (.mul expr7851 .one) (.atom entry66))) (.nat 2))
def expr13676 : Term Entry := (.mul (.mul .one .one) (.atom entry67))
def expr13680 : Term Entry := (.mul (.mul .one .one) (.atom entry65))
def expr13682 : Term Entry := (.div (.add expr13680 expr13680) (.nat 2))
def expr13684 : Term Entry := (.mul (.mul .one .one) (.atom entry64))
def expr13688 : Term Entry := (.mul (.mul .one .one) (.atom entry63))
def expr13695 : Term Entry := (.mul (.mul .one .one) (.atom entry70))
def expr13698 : Term Entry := (.mul (.mul .one .one) (.atom entry71))
def expr13734 : Term Entry := (.mul (.mul .one .one) (.atom entry56))
def expr13738 : Term Entry := (.mul (.mul .one .one) (.atom entry54))
def expr13742 : Term Entry := (.mul (.mul .one .one) (.atom entry52))
def traceBlocks3552 : List (Term Entry) := [
  expr13670, expr13674,
  (.div (.add expr13676 expr13676) (.nat 2)), expr13682,
  (.div (.add expr13684 expr13684) (.nat 2)), (.div (.add expr13688 expr13688) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry70)) (.mul (.mul expr7851 .one) (.atom entry70))) (.nat 2)), (.div (.add expr13695 expr13695) (.nat 2)),
  (.div (.add expr13698 expr13698) (.nat 2)), expr13621,
  expr13623, (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry59)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry59))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry59)) (.mul (.mul (.atom entry416) .one) (.atom entry59))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry59)) (.mul (.mul (.atom entry1358) .one) (.atom entry59))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry59)) (.mul (.mul (.atom entry1353) .one) (.atom entry59))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry59)) (.mul (.mul (.atom entry1360) .one) (.atom entry59))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry59)) (.mul (.mul (.atom entry1361) .one) (.atom entry59))) (.nat 2)), expr13629,
  (.div (.add expr13574 expr13573) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry58)) (.mul (.mul .one .one) (.atom entry60))) (.nat 2)),
  (.div (.add expr13734 expr13734) (.nat 2)), (.div (.add expr13738 expr13738) (.nat 2)),
  (.div (.add expr13742 expr13742) (.nat 2)), expr13674]
def expr13746 : Term Entry := (.mul (.mul .one .one) (.atom entry69))
def expr13752 : Term Entry := (.sub (.sub (.atom entry621) (.mul (.arg (.name .D)) (.atom entry21))) (.mul (.arg (.name .E)) (.atom entry47)))
def expr13753 : Term Entry := (.mul (.mul .one .one) expr13752)
def expr13760 : Term Entry := (.mul (.mul expr7851 expr7851) expr13752)
def traceBlocks3576 : List (Term Entry) := [
  expr13670, (.div (.add expr13746 expr13746) (.nat 2)),
  expr13682, (.div (.add expr13753 expr13753) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) expr13752) (.mul (.mul .one expr7851) expr13752)) (.nat 2)), (.div (.add expr13760 expr13760) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) expr13752) (.mul (.mul .one (.pow expr7851 2)) expr13752)) (.nat 2)), (.div (.add (.mul expr9291 expr13752) (.mul expr9293 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9297 expr13752) (.mul expr9297 expr13752)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) expr13752) (.mul (.mul .one (.atom entry416)) expr13752)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) expr13752) (.mul (.mul expr7851 (.atom entry416)) expr13752)) (.nat 2)), (.div (.add (.mul expr9311 expr13752) (.mul expr9313 expr13752)) (.nat 2)),
  (.div (.add (.mul expr1899 expr13752) (.mul expr1899 expr13752)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) expr13752) (.mul (.mul .one (.atom entry1358)) expr13752)) (.nat 2)),
  (.div (.add (.mul expr9324 expr13752) (.mul expr9326 expr13752)) (.nat 2)), (.div (.add (.mul expr9330 expr13752) (.mul expr9332 expr13752)) (.nat 2)),
  (.div (.add (.mul expr1941 expr13752) (.mul expr1943 expr13752)) (.nat 2)), (.div (.add (.mul expr1947 expr13752) (.mul expr1947 expr13752)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) expr13752) (.mul (.mul .one (.atom entry1353)) expr13752)) (.nat 2)), (.div (.add (.mul expr9349 expr13752) (.mul expr9351 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9355 expr13752) (.mul expr9357 expr13752)) (.nat 2)), (.div (.add (.mul expr9361 expr13752) (.mul expr9363 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9367 expr13752) (.mul expr9369 expr13752)) (.nat 2)), (.div (.add (.mul expr9373 expr13752) (.mul expr9373 expr13752)) (.nat 2))]
def expr13892 : Term Entry := (.sub (.sub (.atom entry574) (.mul (.arg (.name .D)) (.atom entry14))) (.mul (.arg (.name .E)) (.atom entry40)))
def expr13893 : Term Entry := (.mul (.mul .one .one) expr13892)
def expr13896 : Term Entry := (.mul (.mul .one expr7851) expr13892)
def expr13897 : Term Entry := (.mul (.mul expr7851 .one) expr13892)
def expr13927 : Term Entry := (.sub (.sub (.atom entry548) (.mul (.arg (.name .D)) (.atom entry12))) (.mul (.arg (.name .E)) (.atom entry38)))
def expr13928 : Term Entry := (.mul (.mul .one .one) expr13927)
def expr13930 : Term Entry := (.div (.add expr13928 expr13928) (.nat 2))
def traceBlocks3600 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1360) .one) expr13752) (.mul (.mul .one (.atom entry1360)) expr13752)) (.nat 2)), (.div (.add (.mul expr9383 expr13752) (.mul expr9385 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9389 expr13752) (.mul expr9391 expr13752)) (.nat 2)), (.div (.add (.mul expr9395 expr13752) (.mul expr9397 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9401 expr13752) (.mul expr9403 expr13752)) (.nat 2)), (.div (.add (.mul expr9407 expr13752) (.mul expr9409 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9413 expr13752) (.mul expr9413 expr13752)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) expr13752) (.mul (.mul .one (.atom entry1361)) expr13752)) (.nat 2)),
  (.div (.add (.mul expr9423 expr13752) (.mul expr9425 expr13752)) (.nat 2)), (.div (.add (.mul expr9429 expr13752) (.mul expr9431 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9435 expr13752) (.mul expr9437 expr13752)) (.nat 2)), (.div (.add (.mul expr9441 expr13752) (.mul expr9443 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9447 expr13752) (.mul expr9449 expr13752)) (.nat 2)), (.div (.add (.mul expr9453 expr13752) (.mul expr9455 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9459 expr13752) (.mul expr9459 expr13752)) (.nat 2)), (.div (.add expr13893 expr13893) (.nat 2)),
  (.div (.add expr13896 expr13897) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr13892) (.mul (.mul (.pow expr7851 2) .one) expr13892)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr13892) (.mul (.mul (.atom entry416) .one) expr13892)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr13892) (.mul (.mul (.atom entry1358) .one) expr13892)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr13892) (.mul (.mul (.atom entry1353) .one) expr13892)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr13892) (.mul (.mul (.atom entry1360) .one) expr13892)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr13892) (.mul (.mul (.atom entry1361) .one) expr13892)) (.nat 2)), expr13930]
def expr13933 : Term Entry := (.mul (.mul expr7851 expr7851) expr13892)
def expr13960 : Term Entry := (.mul (.mul expr7851 .one) expr13927)
def expr13961 : Term Entry := (.mul (.mul .one expr7851) expr13927)
def expr13964 : Term Entry := (.mul (.mul expr7851 expr7851) expr13927)
def expr13970 : Term Entry := (.sub (.sub (.atom entry596) (.mul (.arg (.name .D)) (.atom entry18))) (.mul (.arg (.name .E)) (.atom entry44)))
def expr13971 : Term Entry := (.mul (.mul .one .one) expr13970)
def expr14005 : Term Entry := (.sub (.sub (.atom entry581) (.mul (.arg (.name .D)) (.atom entry16))) (.mul (.arg (.name .E)) (.atom entry42)))
def expr14010 : Term Entry := (.sub (.sub (.atom entry560) (.mul (.arg (.name .D)) (.atom entry13))) (.mul (.arg (.name .E)) (.atom entry39)))
def expr14022 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry593) (.mul (.arg (.name .D)) (.atom entry17))) (.mul (.arg (.name .E)) (.atom entry43))))
def traceBlocks3624 : List (Term Entry) := [
  (.div (.add expr13897 expr13896) (.nat 2)), (.div (.add expr13933 expr13933) (.nat 2)),
  (.div (.add (.mul expr9293 expr13892) (.mul expr9291 expr13892)) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr13892) (.mul (.mul (.atom entry416) expr7851) expr13892)) (.nat 2)),
  (.div (.add (.mul expr9326 expr13892) (.mul expr9324 expr13892)) (.nat 2)), (.div (.add (.mul expr9351 expr13892) (.mul expr9349 expr13892)) (.nat 2)),
  (.div (.add (.mul expr9385 expr13892) (.mul expr9383 expr13892)) (.nat 2)), (.div (.add (.mul expr9425 expr13892) (.mul expr9423 expr13892)) (.nat 2)),
  (.div (.add expr13960 expr13961) (.nat 2)), (.div (.add expr13964 expr13964) (.nat 2)),
  (.div (.add expr13971 expr13971) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr13970) (.mul (.mul expr7851 .one) expr13970)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr13970) (.mul (.mul (.pow expr7851 2) .one) expr13970)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr13970) (.mul (.mul (.atom entry416) .one) expr13970)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr13970) (.mul (.mul (.atom entry1358) .one) expr13970)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr13970) (.mul (.mul (.atom entry1353) .one) expr13970)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr13970) (.mul (.mul (.atom entry1360) .one) expr13970)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr13970) (.mul (.mul (.atom entry1361) .one) expr13970)) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) expr14005) (.mul (.mul .one .one) expr14010)) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr14005) (.mul (.mul expr7851 .one) expr14010)) (.nat 2)),
  (.div (.add expr14022 expr14022) (.nat 2)), expr13930,
  (.div (.add expr13961 expr13960) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr13927) (.mul (.mul (.pow expr7851 2) .one) expr13927)) (.nat 2))]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows17

/- Erdos1020General/CodeRows18.lean -/
section FileCodeRows18
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr14054 : Term Entry := (.sub (.sub (.atom entry533) (.mul (.arg (.name .D)) (.atom entry10))) (.mul (.arg (.name .E)) (.atom entry36)))
def expr14055 : Term Entry := (.mul (.mul .one .one) expr14054)
def expr14078 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry528) (.mul (.arg (.name .D)) (.atom entry9))) (.mul (.arg (.name .E)) (.atom entry35))))
def expr14084 : Term Entry := (.sub (.sub (.atom entry516) (.mul (.arg (.name .D)) (.atom entry8))) (.mul (.arg (.name .E)) (.atom entry33)))
def expr14085 : Term Entry := (.mul (.mul .one .one) expr14084)
def expr14119 : Term Entry := (.sub (.sub (.atom entry511) (.mul (.arg (.name .D)) (.atom entry6))) (.mul (.arg (.name .E)) (.atom entry31)))
def expr14120 : Term Entry := (.mul (.mul .one .one) expr14119)
def expr14131 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry513) (.mul (.arg (.name .D)) (.atom entry7))) (.mul (.arg (.name .E)) (.atom entry32))))
def expr14138 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry508) (.mul (.arg (.name .D)) (.atom entry5))) (.mul (.arg (.name .E)) (.atom entry30))))
def expr14145 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry625) (.mul (.arg (.name .D)) (.atom entry25))) (.mul (.arg (.name .E)) (.atom entry51))))
def expr14151 : Term Entry := (.sub (.sub (.atom entry504) (.mul (.arg (.name .D)) (.atom entry4))) (.mul (.arg (.name .E)) (.atom entry29)))
def expr14152 : Term Entry := (.mul (.mul .one .one) expr14151)
def traceBlocks3648 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry416)) expr13927) (.mul (.mul (.atom entry416) .one) expr13927)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr13927) (.mul (.mul (.atom entry1358) .one) expr13927)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr13927) (.mul (.mul (.atom entry1353) .one) expr13927)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr13927) (.mul (.mul (.atom entry1360) .one) expr13927)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr13927) (.mul (.mul (.atom entry1361) .one) expr13927)) (.nat 2)), (.div (.add expr14055 expr14055) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr14054) (.mul (.mul expr7851 .one) expr14054)) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry545) (.mul (.arg (.name .D)) (.atom entry11))) (.mul (.arg (.name .E)) (.atom entry37)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry578) (.mul (.arg (.name .D)) (.atom entry15))) (.mul (.arg (.name .E)) (.atom entry41))))) (.nat 2)),
  (.div (.add expr14078 expr14078) (.nat 2)), (.div (.add expr14085 expr14085) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr14084) (.mul (.mul expr7851 .one) expr14084)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr14084) (.mul (.mul (.pow expr7851 2) .one) expr14084)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr14084) (.mul (.mul (.atom entry416) .one) expr14084)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr14084) (.mul (.mul (.atom entry1358) .one) expr14084)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr14084) (.mul (.mul (.atom entry1353) .one) expr14084)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr14084) (.mul (.mul (.atom entry1360) .one) expr14084)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr14084) (.mul (.mul (.atom entry1361) .one) expr14084)) (.nat 2)), (.div (.add expr14120 expr14120) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr14119) (.mul (.mul expr7851 .one) expr14119)) (.nat 2)), (.div (.add expr14131 expr14131) (.nat 2)),
  (.div (.add expr14138 expr14138) (.nat 2)), (.div (.add expr14145 expr14145) (.nat 2)),
  (.div (.add expr14152 expr14152) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr14151) (.mul (.mul expr7851 .one) expr14151)) (.nat 2))]
def expr14186 : Term Entry := (.sub (.sub (.atom entry499) (.mul (.arg (.name .D)) (.atom entry2))) (.mul (.arg (.name .E)) (.atom entry27)))
def expr14187 : Term Entry := (.mul (.mul .one .one) expr14186)
def expr14198 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry501) (.mul (.arg (.name .D)) (.atom entry3))) (.mul (.arg (.name .E)) (.atom entry28))))
def expr14205 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry496) (.mul (.arg (.name .D)) (.atom entry1))) (.mul (.arg (.name .E)) (.atom entry26))))
def expr14224 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry622) (.mul (.arg (.name .D)) (.atom entry22))) (.mul (.arg (.name .E)) (.atom entry48))))
def expr14227 : Term Entry := (.mul (.mul .one .one) (.atom entry106))
def expr14230 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry106))
def expr14231 : Term Entry := (.mul (.mul .one expr7851) (.atom entry106))
def expr14234 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry106))
def expr14248 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry106))
def expr14249 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry106))
def expr14252 : Term Entry := (.mul (.mul (.atom entry416) expr7851) (.atom entry106))
def expr14253 : Term Entry := (.mul (.mul expr7851 (.atom entry416)) (.atom entry106))
def expr14263 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry106))
def expr14264 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry106))
def traceBlocks3672 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr14151) (.mul (.mul (.pow expr7851 2) .one) expr14151)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr14151) (.mul (.mul (.atom entry416) .one) expr14151)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr14151) (.mul (.mul (.atom entry1358) .one) expr14151)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr14151) (.mul (.mul (.atom entry1353) .one) expr14151)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr14151) (.mul (.mul (.atom entry1360) .one) expr14151)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr14151) (.mul (.mul (.atom entry1361) .one) expr14151)) (.nat 2)),
  (.div (.add expr14187 expr14187) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr14186) (.mul (.mul expr7851 .one) expr14186)) (.nat 2)),
  (.div (.add expr14198 expr14198) (.nat 2)), (.div (.add expr14205 expr14205) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry623) (.mul (.arg (.name .D)) (.atom entry23))) (.mul (.arg (.name .E)) (.atom entry49)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry624) (.mul (.arg (.name .D)) (.atom entry24))) (.mul (.arg (.name .E)) (.atom entry50))))) (.nat 2)), (.div (.add expr14224 expr14224) (.nat 2)),
  (.div (.add expr14227 expr14227) (.nat 2)), (.div (.add expr14230 expr14231) (.nat 2)),
  (.div (.add expr14234 expr14234) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry106)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9291 (.atom entry106)) (.mul expr9293 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9297 (.atom entry106)) (.mul expr9297 (.atom entry106))) (.nat 2)),
  (.div (.add expr14248 expr14249) (.nat 2)), (.div (.add expr14252 expr14253) (.nat 2)),
  (.div (.add (.mul expr9311 (.atom entry106)) (.mul expr9313 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry106)) (.mul expr1899 (.atom entry106))) (.nat 2)),
  (.div (.add expr14263 expr14264) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry106)) (.mul expr9326 (.atom entry106))) (.nat 2))]
def expr14305 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry106))
def expr14306 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry106))
def expr14332 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry106))
def expr14333 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry106))
def traceBlocks3696 : List (Term Entry) := [
  (.div (.add (.mul expr9330 (.atom entry106)) (.mul expr9332 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry106)) (.mul expr1943 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry106)) (.mul expr1947 (.atom entry106))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry106)) (.mul (.mul .one (.atom entry1353)) (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9349 (.atom entry106)) (.mul expr9351 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9355 (.atom entry106)) (.mul expr9357 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9361 (.atom entry106)) (.mul expr9363 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9367 (.atom entry106)) (.mul expr9369 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9373 (.atom entry106)) (.mul expr9373 (.atom entry106))) (.nat 2)), (.div (.add expr14305 expr14306) (.nat 2)),
  (.div (.add (.mul expr9383 (.atom entry106)) (.mul expr9385 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9389 (.atom entry106)) (.mul expr9391 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry106)) (.mul expr9397 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry106)) (.mul expr9403 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9407 (.atom entry106)) (.mul expr9409 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry106)) (.mul expr9413 (.atom entry106))) (.nat 2)),
  (.div (.add expr14332 expr14333) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry106)) (.mul expr9425 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9429 (.atom entry106)) (.mul expr9431 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry106)) (.mul expr9437 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry106)) (.mul expr9443 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9447 (.atom entry106)) (.mul expr9449 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry106)) (.mul expr9455 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry106)) (.mul expr9459 (.atom entry106))) (.nat 2))]
def expr14363 : Term Entry := (.mul (.mul .one .one) (.atom entry99))
def expr14366 : Term Entry := (.mul (.mul .one expr7851) (.atom entry99))
def expr14367 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry99))
def expr14374 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry99))
def expr14375 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry99))
def expr14378 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry99))
def expr14379 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry99))
def expr14386 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry99))
def expr14387 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry99))
def expr14390 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry99))
def expr14391 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry99))
def expr14395 : Term Entry := (.mul (.mul .one .one) (.atom entry96))
def expr14397 : Term Entry := (.div (.add expr14395 expr14395) (.nat 2))
def expr14400 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry99))
def expr14427 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry96))
def expr14428 : Term Entry := (.mul (.mul .one expr7851) (.atom entry96))
def expr14431 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry96))
def expr14434 : Term Entry := (.mul (.mul .one .one) (.atom entry103))
def traceBlocks3720 : List (Term Entry) := [
  (.div (.add expr14363 expr14363) (.nat 2)), (.div (.add expr14366 expr14367) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry99)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry99))) (.nat 2)), (.div (.add expr14374 expr14375) (.nat 2)),
  (.div (.add expr14378 expr14379) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry99)) (.mul (.mul (.atom entry1353) .one) (.atom entry99))) (.nat 2)),
  (.div (.add expr14386 expr14387) (.nat 2)), (.div (.add expr14390 expr14391) (.nat 2)),
  expr14397, (.div (.add expr14367 expr14366) (.nat 2)),
  (.div (.add expr14400 expr14400) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry99)) (.mul expr9291 (.atom entry99))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry99)) (.mul (.mul (.atom entry416) expr7851) (.atom entry99))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry99)) (.mul expr9324 (.atom entry99))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry99)) (.mul expr9349 (.atom entry99))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry99)) (.mul expr9383 (.atom entry99))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry99)) (.mul expr9423 (.atom entry99))) (.nat 2)), (.div (.add expr14427 expr14428) (.nat 2)),
  (.div (.add expr14431 expr14431) (.nat 2)), (.div (.add expr14434 expr14434) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry103)) (.mul (.mul expr7851 .one) (.atom entry103))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry103)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry103))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry103)) (.mul (.mul (.atom entry416) .one) (.atom entry103))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry103)) (.mul (.mul (.atom entry1358) .one) (.atom entry103))) (.nat 2))]
def expr14476 : Term Entry := (.mul (.mul .one .one) (.atom entry102))
def expr14506 : Term Entry := (.mul (.mul .one .one) (.atom entry94))
def expr14520 : Term Entry := (.mul (.mul .one .one) (.atom entry93))
def expr14523 : Term Entry := (.mul (.mul .one .one) (.atom entry91))
def expr14526 : Term Entry := (.mul (.mul .one expr7851) (.atom entry91))
def expr14527 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry91))
def expr14534 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry91))
def expr14535 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry91))
def expr14538 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry91))
def expr14539 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry91))
def traceBlocks3744 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry103)) (.mul (.mul (.atom entry1353) .one) (.atom entry103))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry103)) (.mul (.mul (.atom entry1360) .one) (.atom entry103))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry103)) (.mul (.mul (.atom entry1361) .one) (.atom entry103))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry101)) (.mul (.mul .one .one) (.atom entry97))) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry101)) (.mul (.mul expr7851 .one) (.atom entry97))) (.nat 2)), (.div (.add expr14476 expr14476) (.nat 2)),
  expr14397, (.div (.add expr14428 expr14427) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry96)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry96))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry96)) (.mul (.mul (.atom entry416) .one) (.atom entry96))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry96)) (.mul (.mul (.atom entry1358) .one) (.atom entry96))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry96)) (.mul (.mul (.atom entry1353) .one) (.atom entry96))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry96)) (.mul (.mul (.atom entry1360) .one) (.atom entry96))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry96)) (.mul (.mul (.atom entry1361) .one) (.atom entry96))) (.nat 2)),
  (.div (.add expr14506 expr14506) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry94)) (.mul (.mul expr7851 .one) (.atom entry94))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry95)) (.mul (.mul .one .one) (.atom entry100))) (.nat 2)), (.div (.add expr14520 expr14520) (.nat 2)),
  (.div (.add expr14523 expr14523) (.nat 2)), (.div (.add expr14526 expr14527) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry91)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry91))) (.nat 2)), (.div (.add expr14534 expr14535) (.nat 2)),
  (.div (.add expr14538 expr14539) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry91)) (.mul (.mul (.atom entry1353) .one) (.atom entry91))) (.nat 2))]
def expr14546 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry91))
def expr14547 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry91))
def expr14550 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry91))
def expr14551 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry91))
def expr14555 : Term Entry := (.mul (.mul .one .one) (.atom entry89))
def expr14558 : Term Entry := (.mul (.mul .one expr7851) (.atom entry89))
def expr14559 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry89))
def expr14563 : Term Entry := (.mul (.mul .one .one) (.atom entry90))
def expr14567 : Term Entry := (.mul (.mul .one .one) (.atom entry88))
def expr14571 : Term Entry := (.mul (.mul .one .one) (.atom entry110))
def expr14574 : Term Entry := (.mul (.mul .one .one) (.atom entry87))
def expr14577 : Term Entry := (.mul (.mul .one expr7851) (.atom entry87))
def expr14578 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry87))
def expr14585 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry87))
def expr14586 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry87))
def expr14589 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry87))
def expr14590 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry87))
def expr14597 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry87))
def expr14598 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry87))
def expr14601 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry87))
def expr14602 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry87))
def expr14606 : Term Entry := (.mul (.mul .one .one) (.atom entry85))
def expr14609 : Term Entry := (.mul (.mul .one expr7851) (.atom entry85))
def expr14610 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry85))
def expr14614 : Term Entry := (.mul (.mul .one .one) (.atom entry86))
def expr14618 : Term Entry := (.mul (.mul .one .one) (.atom entry84))
def expr14628 : Term Entry := (.mul (.mul .one .one) (.atom entry107))
def expr14635 : Term Entry := (.sub expr14523 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14227) (.mul (.div .one (.arg (.name .m))) expr14574))))
def expr14656 : Term Entry := (.sub (.mul (.mul expr7851 expr7851) (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14234) (.mul (.div .one (.arg (.name .m))) (.mul (.mul expr7851 expr7851) (.atom entry87))))))
def traceBlocks3768 : List (Term Entry) := [
  (.div (.add expr14546 expr14547) (.nat 2)), (.div (.add expr14550 expr14551) (.nat 2)),
  (.div (.add expr14555 expr14555) (.nat 2)), (.div (.add expr14558 expr14559) (.nat 2)),
  (.div (.add expr14563 expr14563) (.nat 2)), (.div (.add expr14567 expr14567) (.nat 2)),
  (.div (.add expr14571 expr14571) (.nat 2)), (.div (.add expr14574 expr14574) (.nat 2)),
  (.div (.add expr14577 expr14578) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry87)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry87))) (.nat 2)),
  (.div (.add expr14585 expr14586) (.nat 2)), (.div (.add expr14589 expr14590) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry87)) (.mul (.mul (.atom entry1353) .one) (.atom entry87))) (.nat 2)), (.div (.add expr14597 expr14598) (.nat 2)),
  (.div (.add expr14601 expr14602) (.nat 2)), (.div (.add expr14606 expr14606) (.nat 2)),
  (.div (.add expr14609 expr14610) (.nat 2)), (.div (.add expr14614 expr14614) (.nat 2)),
  (.div (.add expr14618 expr14618) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry108)) (.mul (.mul .one .one) (.atom entry109))) (.nat 2)),
  (.div (.add expr14628 expr14628) (.nat 2)), (.div (.add expr14635 expr14635) (.nat 2)),
  (.div (.add (.sub expr14527 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14230) (.mul (.div .one (.arg (.name .m))) expr14578)))) (.sub expr14526 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14231) (.mul (.div .one (.arg (.name .m))) expr14577))))) (.nat 2)), (.div (.add expr14656 expr14656) (.nat 2))]
def expr14685 : Term Entry := (.add (.sub (.mul (.mul (.atom entry416) expr7851) (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14252) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry416) expr7851) (.atom entry87)))))) (.sub (.mul (.mul expr7851 (.atom entry416)) (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14253) (.mul (.div .one (.arg (.name .m))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry87)))))))
def expr14693 : Term Entry := (.sub (.mul expr1899 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1899 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr1899 (.atom entry87))))))
def expr14722 : Term Entry := (.add (.sub (.mul expr9324 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9324 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9324 (.atom entry87)))))) (.sub (.mul expr9326 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9326 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9326 (.atom entry87)))))))
def expr14738 : Term Entry := (.add (.sub (.mul expr1941 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1941 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr1941 (.atom entry87)))))) (.sub (.mul expr1943 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1943 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr1943 (.atom entry87)))))))
def expr14746 : Term Entry := (.sub (.mul expr1947 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1947 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr1947 (.atom entry87))))))
def expr14775 : Term Entry := (.add (.sub (.mul expr9383 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9383 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9383 (.atom entry87)))))) (.sub (.mul expr9385 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9385 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9385 (.atom entry87)))))))
def expr14791 : Term Entry := (.add (.sub (.mul expr9395 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9395 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9395 (.atom entry87)))))) (.sub (.mul expr9397 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9397 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9397 (.atom entry87)))))))
def expr14807 : Term Entry := (.add (.sub (.mul expr9401 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9401 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9401 (.atom entry87)))))) (.sub (.mul expr9403 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9403 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9403 (.atom entry87)))))))
def expr14815 : Term Entry := (.sub (.mul expr9413 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9413 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9413 (.atom entry87))))))
def expr14844 : Term Entry := (.add (.sub (.mul expr9423 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9423 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9423 (.atom entry87)))))) (.sub (.mul expr9425 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9425 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9425 (.atom entry87)))))))
def expr14860 : Term Entry := (.add (.sub (.mul expr9435 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9435 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9435 (.atom entry87)))))) (.sub (.mul expr9437 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9437 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9437 (.atom entry87)))))))
def expr14876 : Term Entry := (.add (.sub (.mul expr9441 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9441 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9441 (.atom entry87)))))) (.sub (.mul expr9443 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9443 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9443 (.atom entry87)))))))
def expr14892 : Term Entry := (.add (.sub (.mul expr9453 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9453 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9453 (.atom entry87)))))) (.sub (.mul expr9455 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9455 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9455 (.atom entry87)))))))
def expr14900 : Term Entry := (.sub (.mul expr9459 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9459 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9459 (.atom entry87))))))
def expr14907 : Term Entry := (.sub expr14555 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14363) (.mul (.div .one (.arg (.name .m))) expr14606))))
def expr14936 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry416)) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14374) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry416)) (.atom entry85)))))) (.sub (.mul (.mul (.atom entry416) .one) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14375) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry416) .one) (.atom entry85)))))))
def expr14952 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1358)) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14378) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1358)) (.atom entry85)))))) (.sub (.mul (.mul (.atom entry1358) .one) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14379) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1358) .one) (.atom entry85)))))))
def expr14968 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1360)) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14386) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1360)) (.atom entry85)))))) (.sub (.mul (.mul (.atom entry1360) .one) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14387) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1360) .one) (.atom entry85)))))))
def expr14984 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1361)) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14390) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1361)) (.atom entry85)))))) (.sub (.mul (.mul (.atom entry1361) .one) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14391) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1361) .one) (.atom entry85)))))))
def traceBlocks3792 : List (Term Entry) := [
  (.div (.add (.sub expr14535 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14248) (.mul (.div .one (.arg (.name .m))) expr14586)))) (.sub expr14534 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14249) (.mul (.div .one (.arg (.name .m))) expr14585))))) (.nat 2)), (.div expr14685 (.nat 2)),
  (.div (.add expr14693 expr14693) (.nat 2)), (.div (.add (.sub expr14539 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14263) (.mul (.div .one (.arg (.name .m))) expr14590)))) (.sub expr14538 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14264) (.mul (.div .one (.arg (.name .m))) expr14589))))) (.nat 2)),
  (.div expr14722 (.nat 2)), (.div expr14738 (.nat 2)),
  (.div (.add expr14746 expr14746) (.nat 2)), (.div (.add (.sub expr14547 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14305) (.mul (.div .one (.arg (.name .m))) expr14598)))) (.sub expr14546 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14306) (.mul (.div .one (.arg (.name .m))) expr14597))))) (.nat 2)),
  (.div expr14775 (.nat 2)), (.div expr14791 (.nat 2)),
  (.div expr14807 (.nat 2)), (.div (.add expr14815 expr14815) (.nat 2)),
  (.div (.add (.sub expr14551 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14332) (.mul (.div .one (.arg (.name .m))) expr14602)))) (.sub expr14550 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14333) (.mul (.div .one (.arg (.name .m))) expr14601))))) (.nat 2)), (.div expr14844 (.nat 2)),
  (.div expr14860 (.nat 2)), (.div expr14876 (.nat 2)),
  (.div expr14892 (.nat 2)), (.div (.add expr14900 expr14900) (.nat 2)),
  (.div (.add expr14907 expr14907) (.nat 2)), (.div (.add (.sub expr14558 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14366) (.mul (.div .one (.arg (.name .m))) expr14609)))) (.sub expr14559 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14367) (.mul (.div .one (.arg (.name .m))) expr14610))))) (.nat 2)),
  (.div expr14936 (.nat 2)), (.div expr14952 (.nat 2)),
  (.div expr14968 (.nat 2)), (.div expr14984 (.nat 2))]
def expr14990 : Term Entry := (.sub expr14567 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14395) (.mul (.div .one (.arg (.name .m))) expr14618))))
def expr14993 : Term Entry := (.mul (.mul .one .one) (.atom entry133))
def expr14996 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry133))
def expr14997 : Term Entry := (.mul (.mul .one expr7851) (.atom entry133))
def expr15000 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry133))
def expr15014 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry133))
def expr15015 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry133))
def expr15018 : Term Entry := (.mul (.mul (.atom entry416) expr7851) (.atom entry133))
def expr15019 : Term Entry := (.mul (.mul expr7851 (.atom entry416)) (.atom entry133))
def expr15029 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry133))
def expr15030 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry133))
def expr15071 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry133))
def expr15072 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry133))
def traceBlocks3816 : List (Term Entry) := [
  (.div (.add expr14990 expr14990) (.nat 2)), (.div (.add expr14993 expr14993) (.nat 2)),
  (.div (.add expr14996 expr14997) (.nat 2)), (.div (.add expr15000 expr15000) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry133)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9291 (.atom entry133)) (.mul expr9293 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9297 (.atom entry133)) (.mul expr9297 (.atom entry133))) (.nat 2)), (.div (.add expr15014 expr15015) (.nat 2)),
  (.div (.add expr15018 expr15019) (.nat 2)), (.div (.add (.mul expr9311 (.atom entry133)) (.mul expr9313 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry133)) (.mul expr1899 (.atom entry133))) (.nat 2)), (.div (.add expr15029 expr15030) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry133)) (.mul expr9326 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9330 (.atom entry133)) (.mul expr9332 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry133)) (.mul expr1943 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry133)) (.mul expr1947 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry133)) (.mul (.mul .one (.atom entry1353)) (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9349 (.atom entry133)) (.mul expr9351 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9355 (.atom entry133)) (.mul expr9357 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9361 (.atom entry133)) (.mul expr9363 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9367 (.atom entry133)) (.mul expr9369 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9373 (.atom entry133)) (.mul expr9373 (.atom entry133))) (.nat 2)),
  (.div (.add expr15071 expr15072) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry133)) (.mul expr9385 (.atom entry133))) (.nat 2))]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows18

/- Erdos1020General/CodeRows19.lean -/
section FileCodeRows19
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr15098 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry133))
def expr15099 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry133))
def expr15129 : Term Entry := (.mul (.mul .one .one) (.atom entry126))
def expr15132 : Term Entry := (.mul (.mul .one expr7851) (.atom entry126))
def expr15133 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry126))
def expr15140 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry126))
def expr15141 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry126))
def expr15144 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry126))
def expr15145 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry126))
def expr15152 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry126))
def expr15153 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry126))
def expr15156 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry126))
def expr15157 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry126))
def expr15161 : Term Entry := (.mul (.mul .one .one) (.atom entry123))
def expr15163 : Term Entry := (.div (.add expr15161 expr15161) (.nat 2))
def expr15166 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry126))
def traceBlocks3840 : List (Term Entry) := [
  (.div (.add (.mul expr9389 (.atom entry133)) (.mul expr9391 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry133)) (.mul expr9397 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry133)) (.mul expr9403 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9407 (.atom entry133)) (.mul expr9409 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry133)) (.mul expr9413 (.atom entry133))) (.nat 2)), (.div (.add expr15098 expr15099) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry133)) (.mul expr9425 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9429 (.atom entry133)) (.mul expr9431 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry133)) (.mul expr9437 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry133)) (.mul expr9443 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9447 (.atom entry133)) (.mul expr9449 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry133)) (.mul expr9455 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry133)) (.mul expr9459 (.atom entry133))) (.nat 2)), (.div (.add expr15129 expr15129) (.nat 2)),
  (.div (.add expr15132 expr15133) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry126)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry126))) (.nat 2)),
  (.div (.add expr15140 expr15141) (.nat 2)), (.div (.add expr15144 expr15145) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry126)) (.mul (.mul (.atom entry1353) .one) (.atom entry126))) (.nat 2)), (.div (.add expr15152 expr15153) (.nat 2)),
  (.div (.add expr15156 expr15157) (.nat 2)), expr15163,
  (.div (.add expr15133 expr15132) (.nat 2)), (.div (.add expr15166 expr15166) (.nat 2))]
def expr15193 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry123))
def expr15194 : Term Entry := (.mul (.mul .one expr7851) (.atom entry123))
def expr15197 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry123))
def expr15200 : Term Entry := (.mul (.mul .one .one) (.atom entry130))
def expr15242 : Term Entry := (.mul (.mul .one .one) (.atom entry129))
def traceBlocks3864 : List (Term Entry) := [
  (.div (.add (.mul expr9293 (.atom entry126)) (.mul expr9291 (.atom entry126))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry126)) (.mul (.mul (.atom entry416) expr7851) (.atom entry126))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry126)) (.mul expr9324 (.atom entry126))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry126)) (.mul expr9349 (.atom entry126))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry126)) (.mul expr9383 (.atom entry126))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry126)) (.mul expr9423 (.atom entry126))) (.nat 2)),
  (.div (.add expr15193 expr15194) (.nat 2)), (.div (.add expr15197 expr15197) (.nat 2)),
  (.div (.add expr15200 expr15200) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry130)) (.mul (.mul expr7851 .one) (.atom entry130))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry130)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry130))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry130)) (.mul (.mul (.atom entry416) .one) (.atom entry130))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry130)) (.mul (.mul (.atom entry1358) .one) (.atom entry130))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry130)) (.mul (.mul (.atom entry1353) .one) (.atom entry130))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry130)) (.mul (.mul (.atom entry1360) .one) (.atom entry130))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry130)) (.mul (.mul (.atom entry1361) .one) (.atom entry130))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry128)) (.mul (.mul .one .one) (.atom entry124))) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry128)) (.mul (.mul expr7851 .one) (.atom entry124))) (.nat 2)),
  (.div (.add expr15242 expr15242) (.nat 2)), expr15163,
  (.div (.add expr15194 expr15193) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry123)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry123))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry123)) (.mul (.mul (.atom entry416) .one) (.atom entry123))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry123)) (.mul (.mul (.atom entry1358) .one) (.atom entry123))) (.nat 2))]
def expr15272 : Term Entry := (.mul (.mul .one .one) (.atom entry121))
def expr15286 : Term Entry := (.mul (.mul .one .one) (.atom entry120))
def expr15289 : Term Entry := (.mul (.mul .one .one) (.atom entry118))
def expr15292 : Term Entry := (.mul (.mul .one expr7851) (.atom entry118))
def expr15293 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry118))
def expr15300 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry118))
def expr15301 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry118))
def expr15304 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry118))
def expr15305 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry118))
def expr15312 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry118))
def expr15313 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry118))
def expr15316 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry118))
def expr15317 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry118))
def expr15321 : Term Entry := (.mul (.mul .one .one) (.atom entry116))
def expr15324 : Term Entry := (.mul (.mul .one expr7851) (.atom entry116))
def expr15325 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry116))
def expr15329 : Term Entry := (.mul (.mul .one .one) (.atom entry117))
def expr15333 : Term Entry := (.mul (.mul .one .one) (.atom entry115))
def expr15337 : Term Entry := (.mul (.mul .one .one) (.atom entry137))
def expr15340 : Term Entry := (.mul (.mul .one .one) (.atom entry114))
def expr15343 : Term Entry := (.mul (.mul .one expr7851) (.atom entry114))
def expr15344 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry114))
def expr15351 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry114))
def expr15352 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry114))
def traceBlocks3888 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry123)) (.mul (.mul (.atom entry1353) .one) (.atom entry123))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry123)) (.mul (.mul (.atom entry1360) .one) (.atom entry123))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry123)) (.mul (.mul (.atom entry1361) .one) (.atom entry123))) (.nat 2)), (.div (.add expr15272 expr15272) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry121)) (.mul (.mul expr7851 .one) (.atom entry121))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry122)) (.mul (.mul .one .one) (.atom entry127))) (.nat 2)),
  (.div (.add expr15286 expr15286) (.nat 2)), (.div (.add expr15289 expr15289) (.nat 2)),
  (.div (.add expr15292 expr15293) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry118)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry118))) (.nat 2)),
  (.div (.add expr15300 expr15301) (.nat 2)), (.div (.add expr15304 expr15305) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry118)) (.mul (.mul (.atom entry1353) .one) (.atom entry118))) (.nat 2)), (.div (.add expr15312 expr15313) (.nat 2)),
  (.div (.add expr15316 expr15317) (.nat 2)), (.div (.add expr15321 expr15321) (.nat 2)),
  (.div (.add expr15324 expr15325) (.nat 2)), (.div (.add expr15329 expr15329) (.nat 2)),
  (.div (.add expr15333 expr15333) (.nat 2)), (.div (.add expr15337 expr15337) (.nat 2)),
  (.div (.add expr15340 expr15340) (.nat 2)), (.div (.add expr15343 expr15344) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry114)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry114))) (.nat 2)), (.div (.add expr15351 expr15352) (.nat 2))]
def expr15355 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry114))
def expr15356 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry114))
def expr15363 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry114))
def expr15364 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry114))
def expr15367 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry114))
def expr15368 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry114))
def expr15372 : Term Entry := (.mul (.mul .one .one) (.atom entry112))
def expr15375 : Term Entry := (.mul (.mul .one expr7851) (.atom entry112))
def expr15376 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry112))
def expr15380 : Term Entry := (.mul (.mul .one .one) (.atom entry113))
def expr15384 : Term Entry := (.mul (.mul .one .one) (.atom entry111))
def expr15394 : Term Entry := (.mul (.mul .one .one) (.atom entry134))
def expr15397 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry149))
def expr15398 : Term Entry := (.mul (.mul .one expr7851) (.atom entry149))
def expr15401 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry149))
def expr15429 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry145))
def expr15430 : Term Entry := (.mul (.mul .one expr7851) (.atom entry145))
def expr15433 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry145))
def expr15442 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry143))
def expr15443 : Term Entry := (.mul (.mul .one expr7851) (.atom entry143))
def expr15447 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry141))
def expr15448 : Term Entry := (.mul (.mul .one expr7851) (.atom entry141))
def expr15452 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry139))
def expr15453 : Term Entry := (.mul (.mul .one expr7851) (.atom entry139))
def traceBlocks3912 : List (Term Entry) := [
  (.div (.add expr15355 expr15356) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry114)) (.mul (.mul (.atom entry1353) .one) (.atom entry114))) (.nat 2)),
  (.div (.add expr15363 expr15364) (.nat 2)), (.div (.add expr15367 expr15368) (.nat 2)),
  (.div (.add expr15372 expr15372) (.nat 2)), (.div (.add expr15375 expr15376) (.nat 2)),
  (.div (.add expr15380 expr15380) (.nat 2)), (.div (.add expr15384 expr15384) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry135)) (.mul (.mul .one .one) (.atom entry136))) (.nat 2)), (.div (.add expr15394 expr15394) (.nat 2)),
  (.div (.add expr15397 expr15398) (.nat 2)), (.div (.add expr15401 expr15401) (.nat 2)),
  (.div (.add (.mul expr9293 (.atom entry149)) (.mul expr9291 (.atom entry149))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry149)) (.mul (.mul (.atom entry416) expr7851) (.atom entry149))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry149)) (.mul expr9324 (.atom entry149))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry149)) (.mul expr9349 (.atom entry149))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry149)) (.mul expr9383 (.atom entry149))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry149)) (.mul expr9423 (.atom entry149))) (.nat 2)),
  (.div (.add expr15429 expr15430) (.nat 2)), (.div (.add expr15433 expr15433) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry147)) (.mul (.mul .one expr7851) (.atom entry147))) (.nat 2)), (.div (.add expr15442 expr15443) (.nat 2)),
  (.div (.add expr15447 expr15448) (.nat 2)), (.div (.add expr15452 expr15453) (.nat 2))]
def expr15456 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry155))
def expr15459 : Term Entry := (.mul (.mul .one .one) (.atom entry149))
def expr15468 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry149))
def expr15469 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry149))
def expr15472 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry149))
def expr15473 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry149))
def expr15480 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry149))
def expr15481 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry149))
def expr15484 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry149))
def expr15485 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry149))
def expr15488 : Term Entry := (.mul (.mul .one .one) (.atom entry145))
def expr15490 : Term Entry := (.div (.add expr15488 expr15488) (.nat 2))
def expr15492 : Term Entry := (.div (.add expr15430 expr15429) (.nat 2))
def expr15493 : Term Entry := (.mul (.mul .one .one) (.atom entry147))
def expr15496 : Term Entry := (.mul (.mul .one .one) (.atom entry143))
def expr15498 : Term Entry := (.div (.add expr15496 expr15496) (.nat 2))
def expr15499 : Term Entry := (.mul (.mul .one .one) (.atom entry141))
def expr15502 : Term Entry := (.mul (.mul .one .one) (.atom entry139))
def expr15508 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry155)) (.mul (.mul expr7851 .one) (.atom entry155))) (.nat 2))
def expr15509 : Term Entry := (.mul (.mul .one .one) (.atom entry155))
def expr15511 : Term Entry := (.div (.add expr15509 expr15509) (.nat 2))
def traceBlocks3936 : List (Term Entry) := [
  (.div (.add expr15456 expr15456) (.nat 2)), (.div (.add expr15459 expr15459) (.nat 2)),
  (.div (.add expr15398 expr15397) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry149)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry149))) (.nat 2)),
  (.div (.add expr15468 expr15469) (.nat 2)), (.div (.add expr15472 expr15473) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry149)) (.mul (.mul (.atom entry1353) .one) (.atom entry149))) (.nat 2)), (.div (.add expr15480 expr15481) (.nat 2)),
  (.div (.add expr15484 expr15485) (.nat 2)), expr15490,
  expr15492, (.div (.add expr15493 expr15493) (.nat 2)),
  expr15498, (.div (.add expr15499 expr15499) (.nat 2)),
  (.div (.add expr15502 expr15502) (.nat 2)), expr15508,
  expr15511, expr15511,
  expr15508, (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry155)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry155))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry155)) (.mul (.mul (.atom entry416) .one) (.atom entry155))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry155)) (.mul (.mul (.atom entry1358) .one) (.atom entry155))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry155)) (.mul (.mul (.atom entry1353) .one) (.atom entry155))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry155)) (.mul (.mul (.atom entry1360) .one) (.atom entry155))) (.nat 2))]
def expr15537 : Term Entry := (.mul (.mul .one .one) (.atom entry153))
def expr15539 : Term Entry := (.div (.add expr15537 expr15537) (.nat 2))
def expr15543 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry153)) (.mul (.mul expr7851 .one) (.atom entry153))) (.nat 2))
def expr15545 : Term Entry := (.mul (.mul .one .one) (.atom entry154))
def expr15549 : Term Entry := (.mul (.mul .one .one) (.atom entry152))
def expr15551 : Term Entry := (.div (.add expr15549 expr15549) (.nat 2))
def expr15553 : Term Entry := (.mul (.mul .one .one) (.atom entry151))
def expr15557 : Term Entry := (.mul (.mul .one .one) (.atom entry150))
def expr15565 : Term Entry := (.mul (.mul .one .one) (.atom entry157))
def expr15569 : Term Entry := (.mul (.mul .one .one) (.atom entry158))
def expr15605 : Term Entry := (.mul (.mul .one .one) (.atom entry142))
def expr15609 : Term Entry := (.mul (.mul .one .one) (.atom entry140))
def expr15613 : Term Entry := (.mul (.mul .one .one) (.atom entry138))
def traceBlocks3960 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry155)) (.mul (.mul (.atom entry1361) .one) (.atom entry155))) (.nat 2)), expr15539,
  expr15543, (.div (.add expr15545 expr15545) (.nat 2)),
  expr15551, (.div (.add expr15553 expr15553) (.nat 2)),
  (.div (.add expr15557 expr15557) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry157)) (.mul (.mul expr7851 .one) (.atom entry157))) (.nat 2)),
  (.div (.add expr15565 expr15565) (.nat 2)), (.div (.add expr15569 expr15569) (.nat 2)),
  expr15490, expr15492,
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry145)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry145))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry145)) (.mul (.mul (.atom entry416) .one) (.atom entry145))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry145)) (.mul (.mul (.atom entry1358) .one) (.atom entry145))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry145)) (.mul (.mul (.atom entry1353) .one) (.atom entry145))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry145)) (.mul (.mul (.atom entry1360) .one) (.atom entry145))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry145)) (.mul (.mul (.atom entry1361) .one) (.atom entry145))) (.nat 2)),
  expr15498, (.div (.add expr15443 expr15442) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry144)) (.mul (.mul .one .one) (.atom entry146))) (.nat 2)), (.div (.add expr15605 expr15605) (.nat 2)),
  (.div (.add expr15609 expr15609) (.nat 2)), (.div (.add expr15613 expr15613) (.nat 2))]
def expr15617 : Term Entry := (.mul (.mul .one .one) (.atom entry156))
def expr15624 : Term Entry := (.sub expr15289 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14993) (.mul (.div .one (.arg (.name .m))) expr15340))))
def expr15645 : Term Entry := (.sub (.mul (.mul expr7851 expr7851) (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15000) (.mul (.div .one (.arg (.name .m))) (.mul (.mul expr7851 expr7851) (.atom entry114))))))
def expr15674 : Term Entry := (.add (.sub (.mul (.mul (.atom entry416) expr7851) (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15018) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry416) expr7851) (.atom entry114)))))) (.sub (.mul (.mul expr7851 (.atom entry416)) (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15019) (.mul (.div .one (.arg (.name .m))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry114)))))))
def expr15682 : Term Entry := (.sub (.mul expr1899 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1899 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr1899 (.atom entry114))))))
def expr15711 : Term Entry := (.add (.sub (.mul expr9324 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9324 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9324 (.atom entry114)))))) (.sub (.mul expr9326 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9326 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9326 (.atom entry114)))))))
def expr15727 : Term Entry := (.add (.sub (.mul expr1941 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1941 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr1941 (.atom entry114)))))) (.sub (.mul expr1943 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1943 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr1943 (.atom entry114)))))))
def expr15735 : Term Entry := (.sub (.mul expr1947 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1947 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr1947 (.atom entry114))))))
def expr15764 : Term Entry := (.add (.sub (.mul expr9383 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9383 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9383 (.atom entry114)))))) (.sub (.mul expr9385 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9385 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9385 (.atom entry114)))))))
def expr15780 : Term Entry := (.add (.sub (.mul expr9395 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9395 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9395 (.atom entry114)))))) (.sub (.mul expr9397 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9397 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9397 (.atom entry114)))))))
def expr15796 : Term Entry := (.add (.sub (.mul expr9401 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9401 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9401 (.atom entry114)))))) (.sub (.mul expr9403 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9403 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9403 (.atom entry114)))))))
def expr15804 : Term Entry := (.sub (.mul expr9413 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9413 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9413 (.atom entry114))))))
def expr15833 : Term Entry := (.add (.sub (.mul expr9423 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9423 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9423 (.atom entry114)))))) (.sub (.mul expr9425 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9425 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9425 (.atom entry114)))))))
def expr15849 : Term Entry := (.add (.sub (.mul expr9435 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9435 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9435 (.atom entry114)))))) (.sub (.mul expr9437 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9437 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9437 (.atom entry114)))))))
def expr15865 : Term Entry := (.add (.sub (.mul expr9441 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9441 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9441 (.atom entry114)))))) (.sub (.mul expr9443 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9443 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9443 (.atom entry114)))))))
def expr15881 : Term Entry := (.add (.sub (.mul expr9453 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9453 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9453 (.atom entry114)))))) (.sub (.mul expr9455 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9455 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9455 (.atom entry114)))))))
def traceBlocks3984 : List (Term Entry) := [
  expr15543, expr15539,
  (.div (.add expr15617 expr15617) (.nat 2)), expr15551,
  (.div (.add expr15624 expr15624) (.nat 2)), (.div (.add (.sub expr15293 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14996) (.mul (.div .one (.arg (.name .m))) expr15344)))) (.sub expr15292 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14997) (.mul (.div .one (.arg (.name .m))) expr15343))))) (.nat 2)),
  (.div (.add expr15645 expr15645) (.nat 2)), (.div (.add (.sub expr15301 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15014) (.mul (.div .one (.arg (.name .m))) expr15352)))) (.sub expr15300 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15015) (.mul (.div .one (.arg (.name .m))) expr15351))))) (.nat 2)),
  (.div expr15674 (.nat 2)), (.div (.add expr15682 expr15682) (.nat 2)),
  (.div (.add (.sub expr15305 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15029) (.mul (.div .one (.arg (.name .m))) expr15356)))) (.sub expr15304 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15030) (.mul (.div .one (.arg (.name .m))) expr15355))))) (.nat 2)), (.div expr15711 (.nat 2)),
  (.div expr15727 (.nat 2)), (.div (.add expr15735 expr15735) (.nat 2)),
  (.div (.add (.sub expr15313 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15071) (.mul (.div .one (.arg (.name .m))) expr15364)))) (.sub expr15312 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15072) (.mul (.div .one (.arg (.name .m))) expr15363))))) (.nat 2)), (.div expr15764 (.nat 2)),
  (.div expr15780 (.nat 2)), (.div expr15796 (.nat 2)),
  (.div (.add expr15804 expr15804) (.nat 2)), (.div (.add (.sub expr15317 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15098) (.mul (.div .one (.arg (.name .m))) expr15368)))) (.sub expr15316 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15099) (.mul (.div .one (.arg (.name .m))) expr15367))))) (.nat 2)),
  (.div expr15833 (.nat 2)), (.div expr15849 (.nat 2)),
  (.div expr15865 (.nat 2)), (.div expr15881 (.nat 2))]
def expr15889 : Term Entry := (.sub (.mul expr9459 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9459 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9459 (.atom entry114))))))
def expr15896 : Term Entry := (.sub expr15321 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15129) (.mul (.div .one (.arg (.name .m))) expr15372))))
def expr15925 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry416)) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15140) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry416)) (.atom entry112)))))) (.sub (.mul (.mul (.atom entry416) .one) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15141) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry416) .one) (.atom entry112)))))))
def expr15941 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1358)) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15144) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1358)) (.atom entry112)))))) (.sub (.mul (.mul (.atom entry1358) .one) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15145) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1358) .one) (.atom entry112)))))))
def expr15957 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1360)) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15152) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1360)) (.atom entry112)))))) (.sub (.mul (.mul (.atom entry1360) .one) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15153) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1360) .one) (.atom entry112)))))))
def expr15973 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1361)) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15156) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1361)) (.atom entry112)))))) (.sub (.mul (.mul (.atom entry1361) .one) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15157) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1361) .one) (.atom entry112)))))))
def expr15979 : Term Entry := (.sub expr15333 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15161) (.mul (.div .one (.arg (.name .m))) expr15384))))
def expr15986 : Term Entry := (.sub expr15499 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15459) (.mul (.div .one (.arg (.name .m))) expr15502))))
def expr16015 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry416)) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15468) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry416)) (.atom entry139)))))) (.sub (.mul (.mul (.atom entry416) .one) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15469) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry416) .one) (.atom entry139)))))))
def expr16031 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1358)) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15472) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1358)) (.atom entry139)))))) (.sub (.mul (.mul (.atom entry1358) .one) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15473) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1358) .one) (.atom entry139)))))))
def expr16047 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1360)) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15480) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1360)) (.atom entry139)))))) (.sub (.mul (.mul (.atom entry1360) .one) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15481) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1360) .one) (.atom entry139)))))))
def expr16063 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1361)) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15484) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1361)) (.atom entry139)))))) (.sub (.mul (.mul (.atom entry1361) .one) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15485) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1361) .one) (.atom entry139)))))))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows19

/- Erdos1020General/CodeRows20.lean -/
section FileCodeRows20
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr16069 : Term Entry := (.sub expr15609 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15488) (.mul (.div .one (.arg (.name .m))) expr15613))))
def expr16076 : Term Entry := (.sub expr15553 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15509) (.mul (.div .one (.arg (.name .m))) expr15557))))
def expr16085 : Term Entry := (.mul (.mul expr7851 expr7851) expr8504)
def traceBlocks4008 : List (Term Entry) := [
  (.div (.add expr15889 expr15889) (.nat 2)), (.div (.add expr15896 expr15896) (.nat 2)),
  (.div (.add (.sub expr15324 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15132) (.mul (.div .one (.arg (.name .m))) expr15375)))) (.sub expr15325 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15133) (.mul (.div .one (.arg (.name .m))) expr15376))))) (.nat 2)), (.div expr15925 (.nat 2)),
  (.div expr15941 (.nat 2)), (.div expr15957 (.nat 2)),
  (.div expr15973 (.nat 2)), (.div (.add expr15979 expr15979) (.nat 2)),
  (.div (.add expr15986 expr15986) (.nat 2)), (.div (.add (.sub expr15448 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15398) (.mul (.div .one (.arg (.name .m))) expr15453)))) (.sub expr15447 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15397) (.mul (.div .one (.arg (.name .m))) expr15452))))) (.nat 2)),
  (.div expr16015 (.nat 2)), (.div expr16031 (.nat 2)),
  (.div expr16047 (.nat 2)), (.div expr16063 (.nat 2)),
  (.div (.add expr16069 expr16069) (.nat 2)), (.div (.add expr16076 expr16076) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) expr8504) (.mul (.mul .one .one) expr8504)) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) expr8504) (.mul (.mul .one expr7851) expr8504)) (.nat 2)),
  (.div (.add expr16085 expr16085) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) expr8504) (.mul (.mul .one (.pow expr7851 2)) expr8504)) (.nat 2)),
  (.div (.add (.mul expr9291 expr8504) (.mul expr9293 expr8504)) (.nat 2)), (.div (.add (.mul expr9297 expr8504) (.mul expr9297 expr8504)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) expr8504) (.mul (.mul .one (.atom entry416)) expr8504)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) expr8504) (.mul (.mul expr7851 (.atom entry416)) expr8504)) (.nat 2))]
def traceBlocks4032 : List (Term Entry) := [
  (.div (.add (.mul expr9311 expr8504) (.mul expr9313 expr8504)) (.nat 2)), (.div (.add (.mul expr1899 expr8504) (.mul expr1899 expr8504)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) expr8504) (.mul (.mul .one (.atom entry1358)) expr8504)) (.nat 2)), (.div (.add (.mul expr9324 expr8504) (.mul expr9326 expr8504)) (.nat 2)),
  (.div (.add (.mul expr9330 expr8504) (.mul expr9332 expr8504)) (.nat 2)), (.div (.add (.mul expr1941 expr8504) (.mul expr1943 expr8504)) (.nat 2)),
  (.div (.add (.mul expr1947 expr8504) (.mul expr1947 expr8504)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) expr8504) (.mul (.mul .one (.atom entry1353)) expr8504)) (.nat 2)),
  (.div (.add (.mul expr9349 expr8504) (.mul expr9351 expr8504)) (.nat 2)), (.div (.add (.mul expr9355 expr8504) (.mul expr9357 expr8504)) (.nat 2)),
  (.div (.add (.mul expr9361 expr8504) (.mul expr9363 expr8504)) (.nat 2)), (.div (.add (.mul expr9367 expr8504) (.mul expr9369 expr8504)) (.nat 2)),
  (.div (.add (.mul expr9373 expr8504) (.mul expr9373 expr8504)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1360) .one) expr8504) (.mul (.mul .one (.atom entry1360)) expr8504)) (.nat 2)),
  (.div (.add (.mul expr9383 expr8504) (.mul expr9385 expr8504)) (.nat 2)), (.div (.add (.mul expr9389 expr8504) (.mul expr9391 expr8504)) (.nat 2)),
  (.div (.add (.mul expr9395 expr8504) (.mul expr9397 expr8504)) (.nat 2)), (.div (.add (.mul expr9401 expr8504) (.mul expr9403 expr8504)) (.nat 2)),
  (.div (.add (.mul expr9407 expr8504) (.mul expr9409 expr8504)) (.nat 2)), (.div (.add (.mul expr9413 expr8504) (.mul expr9413 expr8504)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1361) .one) expr8504) (.mul (.mul .one (.atom entry1361)) expr8504)) (.nat 2)), (.div (.add (.mul expr9423 expr8504) (.mul expr9425 expr8504)) (.nat 2)),
  (.div (.add (.mul expr9429 expr8504) (.mul expr9431 expr8504)) (.nat 2)), (.div (.add (.mul expr9435 expr8504) (.mul expr9437 expr8504)) (.nat 2))]
def expr16217 : Term Entry := (.sub (.sub (.atom entry808) (.mul (.arg (.name .E)) (.atom entry99))) (.mul (.arg (.name .T1)) (.atom entry126)))
def expr16218 : Term Entry := (.mul (.mul .one .one) expr16217)
def expr16221 : Term Entry := (.mul (.mul .one expr7851) expr16217)
def expr16222 : Term Entry := (.mul (.mul expr7851 .one) expr16217)
def expr16252 : Term Entry := (.sub (.sub (.atom entry777) (.mul (.arg (.name .E)) (.atom entry96))) (.mul (.arg (.name .T1)) (.atom entry123)))
def expr16253 : Term Entry := (.mul (.mul .one .one) expr16252)
def expr16255 : Term Entry := (.div (.add expr16253 expr16253) (.nat 2))
def expr16258 : Term Entry := (.mul (.mul expr7851 expr7851) expr16217)
def expr16285 : Term Entry := (.mul (.mul expr7851 .one) expr16252)
def expr16286 : Term Entry := (.mul (.mul .one expr7851) expr16252)
def expr16289 : Term Entry := (.mul (.mul expr7851 expr7851) expr16252)
def expr16295 : Term Entry := (.sub (.sub (.atom entry833) (.mul (.arg (.name .E)) (.atom entry103))) (.mul (.arg (.name .T1)) (.atom entry130)))
def expr16296 : Term Entry := (.mul (.mul .one .one) expr16295)
def traceBlocks4056 : List (Term Entry) := [
  (.div (.add (.mul expr9441 expr8504) (.mul expr9443 expr8504)) (.nat 2)), (.div (.add (.mul expr9447 expr8504) (.mul expr9449 expr8504)) (.nat 2)),
  (.div (.add (.mul expr9453 expr8504) (.mul expr9455 expr8504)) (.nat 2)), (.div (.add (.mul expr9459 expr8504) (.mul expr9459 expr8504)) (.nat 2)),
  (.div (.add expr16218 expr16218) (.nat 2)), (.div (.add expr16221 expr16222) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr16217) (.mul (.mul (.pow expr7851 2) .one) expr16217)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr16217) (.mul (.mul (.atom entry416) .one) expr16217)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr16217) (.mul (.mul (.atom entry1358) .one) expr16217)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr16217) (.mul (.mul (.atom entry1353) .one) expr16217)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr16217) (.mul (.mul (.atom entry1360) .one) expr16217)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr16217) (.mul (.mul (.atom entry1361) .one) expr16217)) (.nat 2)),
  expr16255, (.div (.add expr16222 expr16221) (.nat 2)),
  (.div (.add expr16258 expr16258) (.nat 2)), (.div (.add (.mul expr9293 expr16217) (.mul expr9291 expr16217)) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr16217) (.mul (.mul (.atom entry416) expr7851) expr16217)) (.nat 2)), (.div (.add (.mul expr9326 expr16217) (.mul expr9324 expr16217)) (.nat 2)),
  (.div (.add (.mul expr9351 expr16217) (.mul expr9349 expr16217)) (.nat 2)), (.div (.add (.mul expr9385 expr16217) (.mul expr9383 expr16217)) (.nat 2)),
  (.div (.add (.mul expr9425 expr16217) (.mul expr9423 expr16217)) (.nat 2)), (.div (.add expr16285 expr16286) (.nat 2)),
  (.div (.add expr16289 expr16289) (.nat 2)), (.div (.add expr16296 expr16296) (.nat 2))]
def expr16330 : Term Entry := (.sub (.sub (.atom entry815) (.mul (.arg (.name .E)) (.atom entry101))) (.mul (.arg (.name .T1)) (.atom entry128)))
def expr16335 : Term Entry := (.sub (.sub (.atom entry791) (.mul (.arg (.name .E)) (.atom entry97))) (.mul (.arg (.name .T1)) (.atom entry124)))
def expr16347 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry827) (.mul (.arg (.name .E)) (.atom entry102))) (.mul (.arg (.name .T1)) (.atom entry129))))
def expr16379 : Term Entry := (.sub (.sub (.atom entry759) (.mul (.arg (.name .E)) (.atom entry94))) (.mul (.arg (.name .T1)) (.atom entry121)))
def expr16380 : Term Entry := (.mul (.mul .one .one) expr16379)
def expr16403 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry752) (.mul (.arg (.name .E)) (.atom entry93))) (.mul (.arg (.name .T1)) (.atom entry120))))
def traceBlocks4080 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one expr7851) expr16295) (.mul (.mul expr7851 .one) expr16295)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr16295) (.mul (.mul (.pow expr7851 2) .one) expr16295)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr16295) (.mul (.mul (.atom entry416) .one) expr16295)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr16295) (.mul (.mul (.atom entry1358) .one) expr16295)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr16295) (.mul (.mul (.atom entry1353) .one) expr16295)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr16295) (.mul (.mul (.atom entry1360) .one) expr16295)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr16295) (.mul (.mul (.atom entry1361) .one) expr16295)) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr16330) (.mul (.mul .one .one) expr16335)) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr16330) (.mul (.mul expr7851 .one) expr16335)) (.nat 2)), (.div (.add expr16347 expr16347) (.nat 2)),
  expr16255, (.div (.add expr16286 expr16285) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr16252) (.mul (.mul (.pow expr7851 2) .one) expr16252)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr16252) (.mul (.mul (.atom entry416) .one) expr16252)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr16252) (.mul (.mul (.atom entry1358) .one) expr16252)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr16252) (.mul (.mul (.atom entry1353) .one) expr16252)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr16252) (.mul (.mul (.atom entry1360) .one) expr16252)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr16252) (.mul (.mul (.atom entry1361) .one) expr16252)) (.nat 2)),
  (.div (.add expr16380 expr16380) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr16379) (.mul (.mul expr7851 .one) expr16379)) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry771) (.mul (.arg (.name .E)) (.atom entry95))) (.mul (.arg (.name .T1)) (.atom entry122)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry812) (.mul (.arg (.name .E)) (.atom entry100))) (.mul (.arg (.name .T1)) (.atom entry127))))) (.nat 2)), (.div (.add expr16403 expr16403) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) expr8498) (.mul (.mul .one .one) expr8498)) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr8498) (.mul (.mul expr7851 .one) expr8498)) (.nat 2))]
def expr16439 : Term Entry := (.sub (.sub (.atom entry718) (.mul (.arg (.name .E)) (.atom entry89))) (.mul (.arg (.name .T1)) (.atom entry116)))
def expr16440 : Term Entry := (.mul (.mul .one .one) expr16439)
def expr16451 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry722) (.mul (.arg (.name .E)) (.atom entry90))) (.mul (.arg (.name .T1)) (.atom entry117))))
def expr16458 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry715) (.mul (.arg (.name .E)) (.atom entry88))) (.mul (.arg (.name .T1)) (.atom entry115))))
def expr16465 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry867) (.mul (.arg (.name .E)) (.atom entry110))) (.mul (.arg (.name .T1)) (.atom entry137))))
def expr16501 : Term Entry := (.sub (.sub (.atom entry704) (.mul (.arg (.name .E)) (.atom entry85))) (.mul (.arg (.name .T1)) (.atom entry112)))
def expr16502 : Term Entry := (.mul (.mul .one .one) expr16501)
def expr16513 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry708) (.mul (.arg (.name .E)) (.atom entry86))) (.mul (.arg (.name .T1)) (.atom entry113))))
def expr16520 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry701) (.mul (.arg (.name .E)) (.atom entry84))) (.mul (.arg (.name .T1)) (.atom entry111))))
def traceBlocks4104 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr8498) (.mul (.mul (.pow expr7851 2) .one) expr8498)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr8498) (.mul (.mul (.atom entry416) .one) expr8498)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr8498) (.mul (.mul (.atom entry1358) .one) expr8498)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr8498) (.mul (.mul (.atom entry1353) .one) expr8498)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr8498) (.mul (.mul (.atom entry1360) .one) expr8498)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr8498) (.mul (.mul (.atom entry1361) .one) expr8498)) (.nat 2)),
  (.div (.add expr16440 expr16440) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr16439) (.mul (.mul expr7851 .one) expr16439)) (.nat 2)),
  (.div (.add expr16451 expr16451) (.nat 2)), (.div (.add expr16458 expr16458) (.nat 2)),
  (.div (.add expr16465 expr16465) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr8512) (.mul (.mul .one .one) expr8512)) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr8512) (.mul (.mul expr7851 .one) expr8512)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr8512) (.mul (.mul (.pow expr7851 2) .one) expr8512)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr8512) (.mul (.mul (.atom entry416) .one) expr8512)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr8512) (.mul (.mul (.atom entry1358) .one) expr8512)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr8512) (.mul (.mul (.atom entry1353) .one) expr8512)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr8512) (.mul (.mul (.atom entry1360) .one) expr8512)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr8512) (.mul (.mul (.atom entry1361) .one) expr8512)) (.nat 2)), (.div (.add expr16502 expr16502) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr16501) (.mul (.mul expr7851 .one) expr16501)) (.nat 2)), (.div (.add expr16513 expr16513) (.nat 2)),
  (.div (.add expr16520 expr16520) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry865) (.mul (.arg (.name .E)) (.atom entry108))) (.mul (.arg (.name .T1)) (.atom entry135)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry866) (.mul (.arg (.name .E)) (.atom entry109))) (.mul (.arg (.name .T1)) (.atom entry136))))) (.nat 2))]
def expr16539 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry864) (.mul (.arg (.name .E)) (.atom entry107))) (.mul (.arg (.name .T1)) (.atom entry134))))
def expr16543 : Term Entry := (.mul (.mul .one .one) (.atom entry233))
def expr16550 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry233))
def traceBlocks4128 : List (Term Entry) := [
  (.div (.add expr16539 expr16539) (.nat 2)), (.div (.add expr16543 expr16543) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry233)) (.mul (.mul .one expr7851) (.atom entry233))) (.nat 2)), (.div (.add expr16550 expr16550) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry233)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9291 (.atom entry233)) (.mul expr9293 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr9297 (.atom entry233)) (.mul expr9297 (.atom entry233))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry233)) (.mul (.mul .one (.atom entry416)) (.atom entry233))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry233)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9311 (.atom entry233)) (.mul expr9313 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry233)) (.mul expr1899 (.atom entry233))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry233)) (.mul (.mul .one (.atom entry1358)) (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry233)) (.mul expr9326 (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9330 (.atom entry233)) (.mul expr9332 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry233)) (.mul expr1943 (.atom entry233))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry233)) (.mul expr1947 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry233)) (.mul (.mul .one (.atom entry1353)) (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9349 (.atom entry233)) (.mul expr9351 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr9355 (.atom entry233)) (.mul expr9357 (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9361 (.atom entry233)) (.mul expr9363 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr9367 (.atom entry233)) (.mul expr9369 (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9373 (.atom entry233)) (.mul expr9373 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry233)) (.mul (.mul .one (.atom entry1360)) (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry233)) (.mul expr9385 (.atom entry233))) (.nat 2))]
def expr16680 : Term Entry := (.mul (.mul .one .one) (.atom entry228))
def expr16683 : Term Entry := (.mul (.mul .one expr7851) (.atom entry228))
def expr16684 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry228))
def expr16712 : Term Entry := (.mul (.mul .one .one) (.atom entry226))
def expr16714 : Term Entry := (.div (.add expr16712 expr16712) (.nat 2))
def expr16717 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry228))
def traceBlocks4152 : List (Term Entry) := [
  (.div (.add (.mul expr9389 (.atom entry233)) (.mul expr9391 (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry233)) (.mul expr9397 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry233)) (.mul expr9403 (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9407 (.atom entry233)) (.mul expr9409 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry233)) (.mul expr9413 (.atom entry233))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry233)) (.mul (.mul .one (.atom entry1361)) (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry233)) (.mul expr9425 (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9429 (.atom entry233)) (.mul expr9431 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry233)) (.mul expr9437 (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry233)) (.mul expr9443 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr9447 (.atom entry233)) (.mul expr9449 (.atom entry233))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry233)) (.mul expr9455 (.atom entry233))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry233)) (.mul expr9459 (.atom entry233))) (.nat 2)), (.div (.add expr16680 expr16680) (.nat 2)),
  (.div (.add expr16683 expr16684) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry228)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry228))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry228)) (.mul (.mul (.atom entry416) .one) (.atom entry228))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry228)) (.mul (.mul (.atom entry1358) .one) (.atom entry228))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry228)) (.mul (.mul (.atom entry1353) .one) (.atom entry228))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry228)) (.mul (.mul (.atom entry1360) .one) (.atom entry228))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry228)) (.mul (.mul (.atom entry1361) .one) (.atom entry228))) (.nat 2)), expr16714,
  (.div (.add expr16684 expr16683) (.nat 2)), (.div (.add expr16717 expr16717) (.nat 2))]
def expr16744 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry226))
def expr16745 : Term Entry := (.mul (.mul .one expr7851) (.atom entry226))
def expr16748 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry226))
def expr16752 : Term Entry := (.mul (.mul .one .one) (.atom entry232))
def expr16794 : Term Entry := (.mul (.mul .one .one) (.atom entry231))
def traceBlocks4176 : List (Term Entry) := [
  (.div (.add (.mul expr9293 (.atom entry228)) (.mul expr9291 (.atom entry228))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry228)) (.mul (.mul (.atom entry416) expr7851) (.atom entry228))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry228)) (.mul expr9324 (.atom entry228))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry228)) (.mul expr9349 (.atom entry228))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry228)) (.mul expr9383 (.atom entry228))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry228)) (.mul expr9423 (.atom entry228))) (.nat 2)),
  (.div (.add expr16744 expr16745) (.nat 2)), (.div (.add expr16748 expr16748) (.nat 2)),
  (.div (.add expr16752 expr16752) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry232)) (.mul (.mul expr7851 .one) (.atom entry232))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry232)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry232))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry232)) (.mul (.mul (.atom entry416) .one) (.atom entry232))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry232)) (.mul (.mul (.atom entry1358) .one) (.atom entry232))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry232)) (.mul (.mul (.atom entry1353) .one) (.atom entry232))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry232)) (.mul (.mul (.atom entry1360) .one) (.atom entry232))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry232)) (.mul (.mul (.atom entry1361) .one) (.atom entry232))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry230)) (.mul (.mul .one .one) (.atom entry227))) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry230)) (.mul (.mul expr7851 .one) (.atom entry227))) (.nat 2)),
  (.div (.add expr16794 expr16794) (.nat 2)), expr16714,
  (.div (.add expr16745 expr16744) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry226)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry226))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry226)) (.mul (.mul (.atom entry416) .one) (.atom entry226))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry226)) (.mul (.mul (.atom entry1358) .one) (.atom entry226))) (.nat 2))]
def expr16824 : Term Entry := (.mul (.mul .one .one) (.atom entry224))
def expr16838 : Term Entry := (.mul (.mul .one .one) (.atom entry223))
def expr16842 : Term Entry := (.mul (.mul .one .one) (.atom entry222))
def expr16874 : Term Entry := (.mul (.mul .one .one) (.atom entry220))
def expr16882 : Term Entry := (.mul (.mul .one .one) (.atom entry221))
def expr16886 : Term Entry := (.mul (.mul .one .one) (.atom entry219))
def expr16890 : Term Entry := (.mul (.mul .one .one) (.atom entry237))
def expr16894 : Term Entry := (.mul (.mul .one .one) (.atom entry218))
def traceBlocks4200 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry226)) (.mul (.mul (.atom entry1353) .one) (.atom entry226))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry226)) (.mul (.mul (.atom entry1360) .one) (.atom entry226))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry226)) (.mul (.mul (.atom entry1361) .one) (.atom entry226))) (.nat 2)), (.div (.add expr16824 expr16824) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry224)) (.mul (.mul expr7851 .one) (.atom entry224))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry225)) (.mul (.mul .one .one) (.atom entry229))) (.nat 2)),
  (.div (.add expr16838 expr16838) (.nat 2)), (.div (.add expr16842 expr16842) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry222)) (.mul (.mul expr7851 .one) (.atom entry222))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry222)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry222))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry222)) (.mul (.mul (.atom entry416) .one) (.atom entry222))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry222)) (.mul (.mul (.atom entry1358) .one) (.atom entry222))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry222)) (.mul (.mul (.atom entry1353) .one) (.atom entry222))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry222)) (.mul (.mul (.atom entry1360) .one) (.atom entry222))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry222)) (.mul (.mul (.atom entry1361) .one) (.atom entry222))) (.nat 2)), (.div (.add expr16874 expr16874) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry220)) (.mul (.mul expr7851 .one) (.atom entry220))) (.nat 2)), (.div (.add expr16882 expr16882) (.nat 2)),
  (.div (.add expr16886 expr16886) (.nat 2)), (.div (.add expr16890 expr16890) (.nat 2)),
  (.div (.add expr16894 expr16894) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry218)) (.mul (.mul expr7851 .one) (.atom entry218))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry218)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry218))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry218)) (.mul (.mul (.atom entry416) .one) (.atom entry218))) (.nat 2))]
def expr16926 : Term Entry := (.mul (.mul .one .one) (.atom entry216))
def expr16934 : Term Entry := (.mul (.mul .one .one) (.atom entry217))
def expr16938 : Term Entry := (.mul (.mul .one .one) (.atom entry215))
def expr16948 : Term Entry := (.mul (.mul .one .one) (.atom entry234))
def expr16951 : Term Entry := (.mul (.mul .one .one) (.atom entry259))
def expr16958 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry259))
def traceBlocks4224 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry218)) (.mul (.mul (.atom entry1358) .one) (.atom entry218))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry218)) (.mul (.mul (.atom entry1353) .one) (.atom entry218))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry218)) (.mul (.mul (.atom entry1360) .one) (.atom entry218))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry218)) (.mul (.mul (.atom entry1361) .one) (.atom entry218))) (.nat 2)),
  (.div (.add expr16926 expr16926) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry216)) (.mul (.mul expr7851 .one) (.atom entry216))) (.nat 2)),
  (.div (.add expr16934 expr16934) (.nat 2)), (.div (.add expr16938 expr16938) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry235)) (.mul (.mul .one .one) (.atom entry236))) (.nat 2)), (.div (.add expr16948 expr16948) (.nat 2)),
  (.div (.add expr16951 expr16951) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry259)) (.mul (.mul .one expr7851) (.atom entry259))) (.nat 2)),
  (.div (.add expr16958 expr16958) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry259)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9291 (.atom entry259)) (.mul expr9293 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9297 (.atom entry259)) (.mul expr9297 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry259)) (.mul (.mul .one (.atom entry416)) (.atom entry259))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry259)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9311 (.atom entry259)) (.mul expr9313 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry259)) (.mul expr1899 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry259)) (.mul (.mul .one (.atom entry1358)) (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry259)) (.mul expr9326 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9330 (.atom entry259)) (.mul expr9332 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry259)) (.mul expr1943 (.atom entry259))) (.nat 2))]
def expr17087 : Term Entry := (.mul (.mul .one .one) (.atom entry252))
def expr17090 : Term Entry := (.mul (.mul .one expr7851) (.atom entry252))
def expr17091 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry252))
def traceBlocks4248 : List (Term Entry) := [
  (.div (.add (.mul expr1947 (.atom entry259)) (.mul expr1947 (.atom entry259))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry259)) (.mul (.mul .one (.atom entry1353)) (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9349 (.atom entry259)) (.mul expr9351 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9355 (.atom entry259)) (.mul expr9357 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9361 (.atom entry259)) (.mul expr9363 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9367 (.atom entry259)) (.mul expr9369 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9373 (.atom entry259)) (.mul expr9373 (.atom entry259))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry259)) (.mul (.mul .one (.atom entry1360)) (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9383 (.atom entry259)) (.mul expr9385 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9389 (.atom entry259)) (.mul expr9391 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry259)) (.mul expr9397 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry259)) (.mul expr9403 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9407 (.atom entry259)) (.mul expr9409 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry259)) (.mul expr9413 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry259)) (.mul (.mul .one (.atom entry1361)) (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry259)) (.mul expr9425 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9429 (.atom entry259)) (.mul expr9431 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry259)) (.mul expr9437 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry259)) (.mul expr9443 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9447 (.atom entry259)) (.mul expr9449 (.atom entry259))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry259)) (.mul expr9455 (.atom entry259))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry259)) (.mul expr9459 (.atom entry259))) (.nat 2)),
  (.div (.add expr17087 expr17087) (.nat 2)), (.div (.add expr17090 expr17091) (.nat 2))]
def expr17119 : Term Entry := (.mul (.mul .one .one) (.atom entry250))
def expr17121 : Term Entry := (.div (.add expr17119 expr17119) (.nat 2))
def expr17124 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry252))
def expr17151 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry250))
def expr17152 : Term Entry := (.mul (.mul .one expr7851) (.atom entry250))
def expr17155 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry250))
def expr17158 : Term Entry := (.mul (.mul .one .one) (.atom entry256))
def traceBlocks4272 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry252)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry252))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry252)) (.mul (.mul (.atom entry416) .one) (.atom entry252))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry252)) (.mul (.mul (.atom entry1358) .one) (.atom entry252))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry252)) (.mul (.mul (.atom entry1353) .one) (.atom entry252))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry252)) (.mul (.mul (.atom entry1360) .one) (.atom entry252))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry252)) (.mul (.mul (.atom entry1361) .one) (.atom entry252))) (.nat 2)),
  expr17121, (.div (.add expr17091 expr17090) (.nat 2)),
  (.div (.add expr17124 expr17124) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry252)) (.mul expr9291 (.atom entry252))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry252)) (.mul (.mul (.atom entry416) expr7851) (.atom entry252))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry252)) (.mul expr9324 (.atom entry252))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry252)) (.mul expr9349 (.atom entry252))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry252)) (.mul expr9383 (.atom entry252))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry252)) (.mul expr9423 (.atom entry252))) (.nat 2)), (.div (.add expr17151 expr17152) (.nat 2)),
  (.div (.add expr17155 expr17155) (.nat 2)), (.div (.add expr17158 expr17158) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry256)) (.mul (.mul expr7851 .one) (.atom entry256))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry256)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry256))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry256)) (.mul (.mul (.atom entry416) .one) (.atom entry256))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry256)) (.mul (.mul (.atom entry1358) .one) (.atom entry256))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry256)) (.mul (.mul (.atom entry1353) .one) (.atom entry256))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry256)) (.mul (.mul (.atom entry1360) .one) (.atom entry256))) (.nat 2))]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows20
