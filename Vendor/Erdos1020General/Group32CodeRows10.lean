module

public import Vendor.Erdos1020General.Group31CodeRows03

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/CodeRows10.lean -/
section FileCodeRows10
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr7276 : Term Entry := (.add (.sub (.mul expr263 expr7107) (.mul (.arg (.name .Cu)) expr7172)) expr7245)
def expr7282 : Term Entry := (.add (.add (.mul expr271 expr7095) (.mul (.arg (.name .Ju)) expr7110)) expr7119)
def expr7288 : Term Entry := (.add (.add (.mul expr271 expr7100) (.mul (.arg (.name .Ju)) expr7113)) expr7230)
def expr7294 : Term Entry := (.add (.add (.mul expr271 expr7107) (.mul (.arg (.name .Ju)) expr7172)) expr7245)
def expr7301 : Term Entry := (.sub (.add (.mul expr277 expr7095) (.mul expr279 expr7110)) (.mul (.nat 2) expr7119))
def expr7308 : Term Entry := (.sub (.add (.mul expr277 expr7100) (.mul expr279 expr7113)) (.mul (.nat 2) expr7230))
def expr7315 : Term Entry := (.sub (.add (.mul expr277 expr7107) (.mul expr279 expr7172)) (.mul (.nat 2) expr7245))
def expr7320 : Term Entry := (.sub (.atom entry1171) (.add expr73 expr91))
def expr7328 : Term Entry := (.sub (.atom entry1176) (.add expr137 expr155))
def baseBlocks1888 : List (Term Entry) := [
  (.div (.add expr7225 expr7225) (.nat 2)), expr7115,
  expr7174, (.div (.add (.add expr7228 expr7230) (.add expr7228 expr7230)) (.nat 2)),
  (.div (.add (.sub (.atom entry1244) expr7185) (.sub (.atom entry1253) (.add expr7196 (.add expr1245 (.add expr7183 expr7156))))) (.nat 2)), (.div (.add expr7240 expr7240) (.nat 2)),
  (.div (.add (.add expr7243 expr7245) (.add expr7243 expr7245)) (.nat 2)), (.div (.add expr7250 expr7250) (.nat 2)),
  (.div (.add expr7254 expr7254) (.nat 2)), (.div (.add expr7258 expr7258) (.nat 2)),
  (.div (.add expr7264 expr7264) (.nat 2)), (.div (.add expr7270 expr7270) (.nat 2)),
  (.div (.add expr7276 expr7276) (.nat 2)), (.div (.add expr7282 expr7282) (.nat 2)),
  (.div (.add expr7288 expr7288) (.nat 2)), (.div (.add expr7294 expr7294) (.nat 2)),
  (.div (.add expr7301 expr7301) (.nat 2)), (.div (.add expr7308 expr7308) (.nat 2)),
  (.div (.add expr7315 expr7315) (.nat 2)), (.div (.add (.sub (.atom entry1174) expr47) (.sub (.atom entry1174) expr47)) (.nat 2)),
  (.div (.add expr7320 expr7320) (.nat 2)), (.div (.add (.sub (.atom entry1169) expr158) (.sub (.atom entry1169) expr158)) (.nat 2)),
  (.div (.add (.sub (.atom entry1178) expr91) (.sub (.atom entry1178) expr91)) (.nat 2)), (.div (.add expr7328 expr7328) (.nat 2))]
def expr7331 : Term Entry := (.add (.sub (.atom entry1179) expr155) expr259)
def expr7335 : Term Entry := (.div (.add (.atom entry1340) (.atom entry1340)) (.nat 2))
def expr7337 : Term Entry := (.div (.add (.atom entry1341) (.atom entry1341)) (.nat 2))
def expr7339 : Term Entry := (.div (.add (.atom entry1342) (.atom entry1342)) (.nat 2))
def expr7341 : Term Entry := (.div (.add (.atom entry1343) (.atom entry1343)) (.nat 2))
def expr7344 : Term Entry := (.div (.add (.atom entry1344) (.atom entry1344)) (.nat 2))
def expr7352 : Term Entry := (.add (.sub .one (.arg (.name .B))) (.mul expr21 (.sub .one (.atom entry416))))
def expr7355 : Term Entry := (.div (.mul (.arg (.name .fac)) (.sub .one expr7352)) (.arg (.name .b)))
def expr7360 : Term Entry := (.div (.arg (.name .N)) (.add expr9 .one))
def expr7365 : Term Entry := (.neg (.div (.mul (.arg (.name .fac)) (.sub expr7352 (.mul (.mul (.add (.sub .one (.arg (.name .B))) (.mul (.arg (.name .B)) (.div .one (.arg (.name .r))))) expr212) expr7360))) (.arg (.name .b))))
def expr7371 : Term Entry := (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1341)) (.atom entry1342)) (.mul (.mul expr7355 expr7365) (.atom entry1340)))
def expr7377 : Term Entry := (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1342)) (.atom entry1343)) (.mul (.mul expr7355 expr7365) (.atom entry1341)))
def expr7383 : Term Entry := (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1343)) (.atom entry1344)) (.mul (.mul expr7355 expr7365) (.atom entry1342)))
def expr7385 : Term Entry := (.div (.add expr7383 expr7383) (.nat 2))
def expr7389 : Term Entry := (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1344)) (.atom entry1345)) (.mul (.mul expr7355 expr7365) (.atom entry1343)))
def expr7395 : Term Entry := (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1345)) (.atom entry1346)) (.mul (.mul expr7355 expr7365) (.atom entry1344)))
def expr7398 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1338))
def expr7401 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1339))
def expr7404 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1340))
def expr7406 : Term Entry := (.div (.add expr7404 expr7404) (.nat 2))
def expr7407 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1341))
def expr7409 : Term Entry := (.div (.add expr7407 expr7407) (.nat 2))
def expr7410 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1342))
def expr7412 : Term Entry := (.div (.add expr7410 expr7410) (.nat 2))
def baseBlocks1912 : List (Term Entry) := [
  (.div (.add expr7331 expr7331) (.nat 2)), expr7335,
  expr7337, expr7339,
  expr7339, expr7341,
  expr7344, expr7341,
  expr7344, (.div (.add (.atom entry1345) (.atom entry1345)) (.nat 2)),
  (.div (.add (.atom entry1346) (.atom entry1346)) (.nat 2)), (.div (.add expr7371 expr7371) (.nat 2)),
  (.div (.add expr7377 expr7377) (.nat 2)), expr7385,
  expr7385, (.div (.add expr7389 expr7389) (.nat 2)),
  (.div (.add expr7395 expr7395) (.nat 2)), (.div (.add expr7398 expr7398) (.nat 2)),
  (.div (.add expr7401 expr7401) (.nat 2)), expr7406,
  expr7406, expr7409,
  expr7412, expr7409]
def expr7413 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1343))
def expr7416 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1344))
def expr7423 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1339)) (.atom entry1340)) (.mul (.mul expr7355 expr7365) (.atom entry1338))))
def expr7430 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1340)) (.atom entry1341)) (.mul (.mul expr7355 expr7365) (.atom entry1339))))
def expr7433 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr7371)
def expr7435 : Term Entry := (.div (.add expr7433 expr7433) (.nat 2))
def expr7436 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr7377)
def expr7439 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr7383)
def expr7443 : Term Entry := (.sub (.mul (.atom entry1340) (.atom entry1342)) expr2339)
def expr7446 : Term Entry := (.mul (.atom entry1340) (.atom entry1343))
def expr7452 : Term Entry := (.sub (.mul (.atom entry1340) (.atom entry1344)) expr2427)
def expr7456 : Term Entry := (.div (.add (.mul .one .one) (.mul .one .one)) (.nat 2))
def expr7458 : Term Entry := (.div (.add (.mul (.atom entry416) .one) (.mul .one (.atom entry416))) (.nat 2))
def expr7460 : Term Entry := (.div (.add expr1899 expr1899) (.nat 2))
def expr7462 : Term Entry := (.div (.add (.mul (.atom entry1358) .one) (.mul .one (.atom entry1358))) (.nat 2))
def expr7464 : Term Entry := (.div (.add expr1941 expr1943) (.nat 2))
def expr7466 : Term Entry := (.div (.add expr1947 expr1947) (.nat 2))
def expr7468 : Term Entry := (.div (.add (.mul (.atom entry1341) .one) (.mul .one (.atom entry1341))) (.nat 2))
def expr7470 : Term Entry := (.div (.add expr2299 expr2301) (.nat 2))
def expr7472 : Term Entry := (.div (.add expr2305 expr2307) (.nat 2))
def expr7474 : Term Entry := (.div (.add expr2339 expr2339) (.nat 2))
def expr7476 : Term Entry := (.div (.add (.mul (.atom entry1342) .one) (.mul .one (.atom entry1342))) (.nat 2))
def expr7478 : Term Entry := (.div (.add expr2381 expr2383) (.nat 2))
def baseBlocks1936 : List (Term Entry) := [
  expr7412, (.div (.add expr7413 expr7413) (.nat 2)),
  (.div (.add expr7416 expr7416) (.nat 2)), (.div (.add expr7423 expr7423) (.nat 2)),
  (.div (.add expr7430 expr7430) (.nat 2)), expr7435,
  expr7435, (.div (.add expr7436 expr7436) (.nat 2)),
  (.div (.add expr7439 expr7439) (.nat 2)), (.div (.add expr7443 expr7443) (.nat 2)),
  (.div (.add (.sub expr7446 expr2421) (.sub expr7446 expr2423)) (.nat 2)), (.div (.add expr7452 expr7452) (.nat 2)),
  expr7456, expr7458,
  expr7460, expr7462,
  expr7464, expr7466,
  expr7468, expr7470,
  expr7472, expr7474,
  expr7476, expr7478]
def expr7480 : Term Entry := (.div (.add expr2387 expr2389) (.nat 2))
def expr7482 : Term Entry := (.div (.add expr2421 expr2423) (.nat 2))
def expr7484 : Term Entry := (.div (.add expr2427 expr2427) (.nat 2))
def expr7489 : Term Entry := (.div (.add (.mul (.pow (.atom entry416) 2) .one) (.mul .one (.pow (.atom entry416) 2))) (.nat 2))
def expr7493 : Term Entry := (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry416)) (.mul (.atom entry416) (.pow (.atom entry416) 2))) (.nat 2))
def expr7497 : Term Entry := (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1358)) (.mul (.atom entry1358) (.pow (.atom entry416) 2))) (.nat 2))
def expr7501 : Term Entry := (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1341)) (.mul (.atom entry1341) (.pow (.atom entry416) 2))) (.nat 2))
def expr7505 : Term Entry := (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1342)) (.mul (.atom entry1342) (.pow (.atom entry416) 2))) (.nat 2))
def expr7506 : Term Entry := (.mul (.pow (.atom entry416) 2) (.pow (.atom entry416) 2))
def expr7508 : Term Entry := (.div (.add expr7506 expr7506) (.nat 2))
def expr7512 : Term Entry := (.div (.add (.mul expr1943 .one) (.mul .one expr1943)) (.nat 2))
def expr7516 : Term Entry := (.div (.add (.mul expr1943 (.atom entry416)) (.mul (.atom entry416) expr1943)) (.nat 2))
def expr7520 : Term Entry := (.div (.add (.mul expr1943 (.atom entry1358)) (.mul (.atom entry1358) expr1943)) (.nat 2))
def expr7521 : Term Entry := (.mul expr1943 (.atom entry1341))
def expr7522 : Term Entry := (.mul (.atom entry1341) expr1943)
def expr7525 : Term Entry := (.mul expr1943 (.atom entry1342))
def expr7526 : Term Entry := (.mul (.atom entry1342) expr1943)
def expr7529 : Term Entry := (.mul expr1943 (.pow (.atom entry416) 2))
def expr7530 : Term Entry := (.mul (.pow (.atom entry416) 2) expr1943)
def expr7535 : Term Entry := (.div (.add (.mul expr1943 expr1943) (.mul expr1943 expr1943)) (.nat 2))
def expr7540 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) .one) (.mul .one (.pow (.atom entry1358) 2))) (.nat 2))
def expr7544 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry416)) (.mul (.atom entry416) (.pow (.atom entry1358) 2))) (.nat 2))
def expr7548 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1358)) (.mul (.atom entry1358) (.pow (.atom entry1358) 2))) (.nat 2))
def expr7552 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1341)) (.mul (.atom entry1341) (.pow (.atom entry1358) 2))) (.nat 2))
def expr7556 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1342)) (.mul (.atom entry1342) (.pow (.atom entry1358) 2))) (.nat 2))
def expr7560 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.pow (.atom entry1358) 2))) (.nat 2))
def expr7564 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) expr1943) (.mul expr1943 (.pow (.atom entry1358) 2))) (.nat 2))
def expr7565 : Term Entry := (.mul (.pow (.atom entry1358) 2) (.pow (.atom entry1358) 2))
def expr7567 : Term Entry := (.div (.add expr7565 expr7565) (.nat 2))
def baseBlocks1960 : List (Term Entry) := [
  expr7480, expr7482,
  expr7484, expr7489,
  expr7493, expr7497,
  expr7501, expr7505,
  expr7508, expr7512,
  expr7516, expr7520,
  (.div (.add expr7521 expr7522) (.nat 2)), (.div (.add expr7525 expr7526) (.nat 2)),
  (.div (.add expr7529 expr7530) (.nat 2)), expr7535,
  expr7540, expr7544,
  expr7548, expr7552,
  expr7556, expr7560,
  expr7564, expr7567]
def baseBlocks1984 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry808) .one) (.mul .one (.atom entry808))) (.nat 2)), (.div (.add (.mul (.atom entry808) (.atom entry416)) (.mul (.atom entry416) (.atom entry808))) (.nat 2)),
  (.div (.add (.mul (.atom entry808) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry808))) (.nat 2)), (.div (.add (.mul (.atom entry808) (.atom entry1341)) (.mul (.atom entry1341) (.atom entry808))) (.nat 2)),
  (.div (.add (.mul (.atom entry808) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry808))) (.nat 2)), (.div (.add (.mul (.atom entry808) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry808))) (.nat 2)),
  (.div (.add (.mul (.atom entry808) expr1943) (.mul expr1943 (.atom entry808))) (.nat 2)), (.div (.add (.mul (.atom entry808) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry808))) (.nat 2)),
  (.div (.add expr693 expr693) (.nat 2)), (.div (.add (.mul (.atom entry777) .one) (.mul .one (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.atom entry777) (.atom entry416)) (.mul (.atom entry416) (.atom entry777))) (.nat 2)), (.div (.add (.mul (.atom entry777) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.atom entry777) (.atom entry1341)) (.mul (.atom entry1341) (.atom entry777))) (.nat 2)), (.div (.add (.mul (.atom entry777) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.atom entry777) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry777))) (.nat 2)), (.div (.add (.mul (.atom entry777) expr1943) (.mul expr1943 (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.atom entry777) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry777))) (.nat 2)), (.div (.add expr737 expr742) (.nat 2)),
  (.div (.add expr752 expr752) (.nat 2)), (.div (.add (.mul (.atom entry833) .one) (.mul .one (.atom entry833))) (.nat 2)),
  (.div (.add (.mul (.atom entry833) (.atom entry416)) (.mul (.atom entry416) (.atom entry833))) (.nat 2)), (.div (.add (.mul (.atom entry833) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry833))) (.nat 2)),
  (.div (.add (.mul (.atom entry833) (.atom entry1341)) (.mul (.atom entry1341) (.atom entry833))) (.nat 2)), (.div (.add (.mul (.atom entry833) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry833))) (.nat 2))]
def expr7714 : Term Entry := (.sub (.atom entry416) (.arg (.name .eLo)))
def expr7717 : Term Entry := (.div (.add (.mul expr7714 (.mul .one .one)) (.mul expr7714 (.mul .one .one))) (.nat 2))
def expr7721 : Term Entry := (.div (.add (.mul expr7714 (.mul (.atom entry416) .one)) (.mul expr7714 (.mul .one (.atom entry416)))) (.nat 2))
def expr7724 : Term Entry := (.div (.add (.mul expr7714 expr1899) (.mul expr7714 expr1899)) (.nat 2))
def expr7728 : Term Entry := (.div (.add (.mul expr7714 (.mul (.atom entry1358) .one)) (.mul expr7714 (.mul .one (.atom entry1358)))) (.nat 2))
def expr7735 : Term Entry := (.div (.add (.mul expr7714 expr1947) (.mul expr7714 expr1947)) (.nat 2))
def baseBlocks2008 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry833) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry833))) (.nat 2)), (.div (.add (.mul (.atom entry833) expr1943) (.mul expr1943 (.atom entry833))) (.nat 2)),
  (.div (.add (.mul (.atom entry833) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry833))) (.nat 2)), (.div (.add expr1162 expr1167) (.nat 2)),
  (.div (.add expr1176 expr1181) (.nat 2)), (.div (.add expr1263 expr1263) (.nat 2)),
  (.div (.add (.mul (.atom entry1012) .one) (.mul .one (.atom entry1012))) (.nat 2)), (.div (.add (.mul (.atom entry1012) (.atom entry416)) (.mul (.atom entry416) (.atom entry1012))) (.nat 2)),
  (.div (.add (.mul (.atom entry1012) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry1012))) (.nat 2)), (.div (.add (.mul (.atom entry1012) (.atom entry1341)) (.mul (.atom entry1341) (.atom entry1012))) (.nat 2)),
  (.div (.add (.mul (.atom entry1012) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry1012))) (.nat 2)), (.div (.add (.mul (.atom entry1012) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry1012))) (.nat 2)),
  (.div (.add (.mul (.atom entry1012) expr1943) (.mul expr1943 (.atom entry1012))) (.nat 2)), (.div (.add (.mul (.atom entry1012) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry1012))) (.nat 2)),
  (.div (.add expr1308 expr1313) (.nat 2)), (.div (.add expr1334 expr1339) (.nat 2)),
  (.div (.add expr1423 expr1428) (.nat 2)), (.div (.add expr1441 expr1441) (.nat 2)),
  expr7717, expr7721,
  expr7724, expr7728,
  (.div (.add (.mul expr7714 expr1941) (.mul expr7714 expr1943)) (.nat 2)), expr7735]
def expr7737 : Term Entry := (.sub (.arg (.name .eHi)) (.atom entry416))
def expr7740 : Term Entry := (.div (.add (.mul expr7737 (.mul .one .one)) (.mul expr7737 (.mul .one .one))) (.nat 2))
def expr7744 : Term Entry := (.div (.add (.mul expr7737 (.mul (.atom entry416) .one)) (.mul expr7737 (.mul .one (.atom entry416)))) (.nat 2))
def expr7747 : Term Entry := (.div (.add (.mul expr7737 expr1899) (.mul expr7737 expr1899)) (.nat 2))
def expr7751 : Term Entry := (.div (.add (.mul expr7737 (.mul (.atom entry1358) .one)) (.mul expr7737 (.mul .one (.atom entry1358)))) (.nat 2))
def expr7758 : Term Entry := (.div (.add (.mul expr7737 expr1947) (.mul expr7737 expr1947)) (.nat 2))
def expr7760 : Term Entry := (.mul (.mul expr7737 expr7714) (.mul .one .one))
def expr7767 : Term Entry := (.mul (.mul expr7737 expr7714) expr1899)
def expr7778 : Term Entry := (.mul (.mul expr7737 expr7714) expr1947)
def expr7782 : Term Entry := (.sub (.atom entry1358) (.arg (.name .vLo)))
def expr7785 : Term Entry := (.div (.add (.mul expr7782 (.mul .one .one)) (.mul expr7782 (.mul .one .one))) (.nat 2))
def expr7789 : Term Entry := (.div (.add (.mul expr7782 (.mul (.atom entry416) .one)) (.mul expr7782 (.mul .one (.atom entry416)))) (.nat 2))
def expr7792 : Term Entry := (.div (.add (.mul expr7782 expr1899) (.mul expr7782 expr1899)) (.nat 2))
def expr7796 : Term Entry := (.div (.add (.mul expr7782 (.mul (.atom entry1358) .one)) (.mul expr7782 (.mul .one (.atom entry1358)))) (.nat 2))
def expr7803 : Term Entry := (.div (.add (.mul expr7782 expr1947) (.mul expr7782 expr1947)) (.nat 2))
def expr7805 : Term Entry := (.sub (.arg (.name .vHi)) (.atom entry1358))
def expr7808 : Term Entry := (.div (.add (.mul expr7805 (.mul .one .one)) (.mul expr7805 (.mul .one .one))) (.nat 2))
def expr7812 : Term Entry := (.div (.add (.mul expr7805 (.mul (.atom entry416) .one)) (.mul expr7805 (.mul .one (.atom entry416)))) (.nat 2))
def expr7815 : Term Entry := (.div (.add (.mul expr7805 expr1899) (.mul expr7805 expr1899)) (.nat 2))
def expr7819 : Term Entry := (.div (.add (.mul expr7805 (.mul (.atom entry1358) .one)) (.mul expr7805 (.mul .one (.atom entry1358)))) (.nat 2))
def expr7826 : Term Entry := (.div (.add (.mul expr7805 expr1947) (.mul expr7805 expr1947)) (.nat 2))
def baseBlocks2032 : List (Term Entry) := [
  expr7740, expr7744,
  expr7747, expr7751,
  (.div (.add (.mul expr7737 expr1941) (.mul expr7737 expr1943)) (.nat 2)), expr7758,
  (.div (.add expr7760 expr7760) (.nat 2)), (.div (.add (.mul (.mul expr7737 expr7714) (.mul (.atom entry416) .one)) (.mul (.mul expr7737 expr7714) (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add expr7767 expr7767) (.nat 2)), (.div (.add (.mul (.mul expr7737 expr7714) (.mul (.atom entry1358) .one)) (.mul (.mul expr7737 expr7714) (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7737 expr7714) expr1941) (.mul (.mul expr7737 expr7714) expr1943)) (.nat 2)), (.div (.add expr7778 expr7778) (.nat 2)),
  expr7785, expr7789,
  expr7792, expr7796,
  (.div (.add (.mul expr7782 expr1941) (.mul expr7782 expr1943)) (.nat 2)), expr7803,
  expr7808, expr7812,
  expr7815, expr7819,
  (.div (.add (.mul expr7805 expr1941) (.mul expr7805 expr1943)) (.nat 2)), expr7826]
def expr7828 : Term Entry := (.mul (.mul expr7805 expr7782) (.mul .one .one))
def expr7835 : Term Entry := (.mul (.mul expr7805 expr7782) expr1899)
def expr7846 : Term Entry := (.mul (.mul expr7805 expr7782) expr1947)
def baseBlocks2056 : List (Term Entry) := [
  (.div (.add expr7828 expr7828) (.nat 2)), (.div (.add (.mul (.mul expr7805 expr7782) (.mul (.atom entry416) .one)) (.mul (.mul expr7805 expr7782) (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add expr7835 expr7835) (.nat 2)), (.div (.add (.mul (.mul expr7805 expr7782) (.mul (.atom entry1358) .one)) (.mul (.mul expr7805 expr7782) (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7805 expr7782) expr1941) (.mul (.mul expr7805 expr7782) expr1943)) (.nat 2)), (.div (.add expr7846 expr7846) (.nat 2))]
def baseBlocks : List (Term Entry) :=
  baseBlocks16 ++ baseBlocks40 ++ baseBlocks64 ++ baseBlocks88 ++ baseBlocks112 ++
  baseBlocks136 ++ baseBlocks160 ++ baseBlocks184 ++ baseBlocks208 ++ baseBlocks232 ++
  baseBlocks256 ++ baseBlocks280 ++ baseBlocks304 ++ baseBlocks328 ++ baseBlocks352 ++
  baseBlocks376 ++ baseBlocks400 ++ baseBlocks424 ++ baseBlocks448 ++ baseBlocks472 ++
  baseBlocks496 ++ baseBlocks520 ++ baseBlocks544 ++ baseBlocks568 ++ baseBlocks592 ++
  baseBlocks616 ++ baseBlocks640 ++ baseBlocks664 ++ baseBlocks688 ++ baseBlocks712 ++
  baseBlocks736 ++ baseBlocks760 ++ baseBlocks784 ++ baseBlocks808 ++ baseBlocks832 ++
  baseBlocks856 ++ baseBlocks880 ++ baseBlocks904 ++ baseBlocks928 ++ baseBlocks952 ++
  baseBlocks976 ++ baseBlocks1000 ++ baseBlocks1024 ++ baseBlocks1048 ++ baseBlocks1072 ++
  baseBlocks1096 ++ baseBlocks1120 ++ baseBlocks1144 ++ baseBlocks1168 ++ baseBlocks1192 ++
  baseBlocks1216 ++ baseBlocks1240 ++ baseBlocks1264 ++ baseBlocks1288 ++ baseBlocks1312 ++
  baseBlocks1336 ++ baseBlocks1360 ++ baseBlocks1384 ++ baseBlocks1408 ++ baseBlocks1432 ++
  baseBlocks1456 ++ baseBlocks1480 ++ baseBlocks1504 ++ baseBlocks1528 ++ baseBlocks1552 ++
  baseBlocks1576 ++ baseBlocks1600 ++ baseBlocks1624 ++ baseBlocks1648 ++ baseBlocks1672 ++
  baseBlocks1696 ++ baseBlocks1720 ++ baseBlocks1744 ++ baseBlocks1768 ++ baseBlocks1792 ++
  baseBlocks1816 ++ baseBlocks1840 ++ baseBlocks1864 ++ baseBlocks1888 ++ baseBlocks1912 ++
  baseBlocks1936 ++ baseBlocks1960 ++ baseBlocks1984 ++ baseBlocks2008 ++ baseBlocks2032 ++
  baseBlocks2056

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows10

/- Erdos1020General/CodeRows11.lean -/
section FileCodeRows11
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr7851 : Term Entry := (.div (.atom entry1352) (.mul (.arg (.name .m)) expr13))
def expr7853 : Term Entry := (.sub expr7851 (.atom entry1348))
def expr7855 : Term Entry := (.sub (.atom entry1348) (.atom entry1359))
def expr7858 : Term Entry := (.div (.div .one (.arg (.name .r))) (.mul (.add .one (.div .one (.arg (.name .m)))) expr217))
def expr7861 : Term Entry := (.sub expr7851 (.mul (.neg expr7858) expr7851))
def expr7867 : Term Entry := (.sub expr7355 (.div (.mul (.mul (.mul (.mul (.arg (.name .fac)) (.arg (.name .B))) (.div .one (.arg (.name .r)))) (.sub .one expr212)) expr7360) (.arg (.name .b))))
def expr7869 : Term Entry := (.mul (.neg expr7858) (.arg (.name .Cu)))
def expr7871 : Term Entry := (.sub (.arg (.name .Cu)) expr7851)
def expr7873 : Term Entry := (.sub (.atom entry1348) (.mul (.neg expr7858) expr7851))
def expr7874 : Term Entry := (.sub expr7867 (.atom entry1348))
def expr7875 : Term Entry := (.sub (.atom entry1348) expr7869)
def expr7876 : Term Entry := (.sub (.arg (.name .Cu)) (.atom entry1348))
def expr7878 : Term Entry := (.sub (.atom entry1359) (.mul (.neg expr7858) expr7851))
def expr7880 : Term Entry := (.sub (.atom entry1359) expr7869)
def expr7881 : Term Entry := (.sub (.arg (.name .Cu)) (.atom entry1359))
def expr7887 : Term Entry := (.sub (.atom entry1353) (.mul (.mul expr13 (.arg (.name .m))) (.pow expr7851 2)))
def expr7888 : Term Entry := (.sub (.atom entry1340) (.atom entry1353))
def expr7891 : Term Entry := (.sub expr7888 (.mul (.mul (.mul expr13 (.arg (.name .m))) expr7858) (.pow expr7851 2)))
def expr7896 : Term Entry := (.div (.atom entry1353) (.mul expr13 (.arg (.name .m))))
def expr7902 : Term Entry := (.sub (.sub (.mul (.add (.arg (.name .Cu)) (.atom entry1348)) expr7851) (.mul (.arg (.name .Cu)) (.atom entry1348))) expr7896)
def traceRows2062 : List (Term Entry) := [
  expr7851, expr7853,
  expr7855, expr7861,
  (.sub expr7867 expr7851), (.mul (.sub expr7851 expr7869) expr7871),
  expr7873, expr7874,
  (.mul expr7875 expr7876), expr7878,
  (.sub expr7867 (.atom entry1359)), (.mul expr7880 expr7881),
  expr7887, expr7891,
  (.sub (.sub (.mul (.add expr7867 (.atom entry1348)) expr7851) (.mul expr7867 (.atom entry1348))) expr7896), expr7902,
  (.sub (.mul expr7871 (.sub expr7851 expr7869)) (.div expr7887 (.mul expr13 (.arg (.name .m))))), (.atom entry1360),
  (.sub .one (.atom entry1360)), (.atom entry1361),
  (.sub .one (.atom entry1361)), (.atom entry1349),
  (.sub .one (.atom entry1349)), (.atom entry1350)]
def expr7929 : Term Entry := (.add (.mul (.sub .one (.arg (.name .Bt))) (.atom entry1360)) (.mul (.arg (.name .Bt)) (.atom entry1361)))
def expr7933 : Term Entry := (.sub expr7929 (.arg (.name .baseRate)))
def expr7935 : Term Entry := (.sub (.arg (.name .highRate)) expr7929)
def expr7942 : Term Entry := (.div (.sub .one (.arg (.name .B))) (.sub .one (.arg (.name .b))))
def expr7945 : Term Entry := (.mul (.sub .one (.arg (.name .E))) (.atom entry1360))
def expr7948 : Term Entry := (.mul (.sub .one (.arg (.name .b))) (.sub (.atom entry416) (.arg (.name .eStar))))
def expr7953 : Term Entry := (.div (.mul (.arg (.name .B)) expr220) (.arg (.name .b)))
def expr7955 : Term Entry := (.mul (.arg (.name .E)) (.atom entry1361))
def expr7960 : Term Entry := (.mul (.div (.sub .one (.arg (.name .b))) (.arg (.name .b))) (.arg (.name .E)))
def expr7961 : Term Entry := (.mul expr7960 (.atom entry1349))
def expr7962 : Term Entry := (.sub (.sub expr7945 expr7948) expr7961)
def expr7973 : Term Entry := (.mul (.arg (.name .T1)) (.atom entry1350))
def expr7974 : Term Entry := (.sub (.add expr7955 expr7948) expr7973)
def traceRows2086 : List (Term Entry) := [
  (.sub .one (.atom entry1350)), (.atom entry1336),
  (.sub .one (.atom entry1336)), (.atom entry1337),
  (.sub .one (.atom entry1337)), (.sub (.atom entry1336) (.atom entry1349)),
  (.sub (.atom entry1349) (.mul (.div .one (.arg (.name .m))) (.atom entry1336))), (.sub (.atom entry1337) (.atom entry1350)),
  (.sub (.atom entry1350) (.mul (.div .one (.arg (.name .m))) (.atom entry1337))), (.sub (.atom entry1337) (.atom entry1336)),
  (.sub expr7929 (.arg (.name .piMin))), (.mul expr7933 expr7935),
  (.mul expr7853 expr7871), (.add (.add (.mul (.div .one (.arg (.name .r))) (.sub (.mul (.mul expr13 (.arg (.name .m))) expr7851) (.mul (.mul expr13 (.arg (.name .m))) expr7867))) (.mul expr7942 (.sub expr7945 expr7948))) (.mul (.mul expr217 expr7953) (.add expr7955 expr7948))),
  (.mul expr7962 .one), (.mul expr7962 expr7714),
  (.mul expr7962 expr7737), (.mul expr7962 expr7782),
  (.mul expr7962 expr7805), (.mul expr7962 expr7871),
  (.mul expr7962 expr7851), (.mul expr7962 expr7933),
  (.mul expr7962 expr7935), (.mul expr7974 .one)]
def expr7992 : Term Entry := (.sub (.mul (.mul expr13 (.arg (.name .m))) (.sub expr7867 expr7851)) (.add (.mul expr7942 (.sub (.mul (.nat 2) (.sub expr7945 expr7948)) expr7961)) (.mul expr7953 (.sub (.mul (.nat 2) (.add expr7955 expr7948)) expr7973))))
def expr8002 : Term Entry := (.sub (.atom entry1360) (.atom entry1361))
def traceRows2110 : List (Term Entry) := [
  (.mul expr7974 expr7714), (.mul expr7974 expr7737),
  (.mul expr7974 expr7782), (.mul expr7974 expr7805),
  (.mul expr7974 expr7871), (.mul expr7974 expr7851),
  (.mul expr7974 expr7933), (.mul expr7974 expr7935),
  (.mul expr7992 .one), (.mul expr7992 expr7714),
  (.mul expr7992 expr7737), (.mul expr7992 expr7782),
  (.mul expr7992 expr7805), (.mul expr7992 expr7871),
  (.mul expr7992 expr7851), (.mul expr7992 expr7933),
  (.mul expr7992 expr7935), (.mul expr8002 .one),
  (.mul expr8002 expr7714), (.mul expr8002 expr7737),
  (.mul expr8002 expr7782), (.mul expr8002 expr7805),
  (.mul expr8002 expr7871), (.mul expr8002 expr7851)]
def expr8012 : Term Entry := (.sub (.atom entry1350) (.atom entry1349))
def traceRows2134 : List (Term Entry) := [
  (.mul expr8002 expr7933), (.mul expr8002 expr7935),
  (.mul expr8012 .one), (.mul expr8012 expr7714),
  (.mul expr8012 expr7737), (.mul expr8012 expr7782),
  (.mul expr8012 expr7805), (.mul expr8012 expr7871),
  (.mul expr8012 expr7851), (.mul expr8012 expr7933),
  (.mul expr8012 expr7935), (.mul expr7933 .one),
  (.mul expr7933 expr7714), (.mul expr7933 expr7737),
  (.mul expr7933 expr7782), (.mul expr7933 expr7805),
  (.mul expr7933 expr7871), (.mul expr7933 expr7851),
  (.mul expr7933 expr7933), (.mul expr7933 expr7935),
  (.mul expr7935 .one), (.mul expr7935 expr7714),
  (.mul expr7935 expr7737), (.mul expr7935 expr7782)]
def expr8039 : Term Entry := (.sub (.atom entry1360) (.arg (.name .baseRate)))
def expr8050 : Term Entry := (.sub (.div (.arg (.name .highRate)) (.sub .one (.arg (.name .Bt)))) (.atom entry1360))
def expr8060 : Term Entry := (.sub (.sub .one (.atom entry1360)) (.atom entry1336))
def traceRows2158 : List (Term Entry) := [
  (.mul expr7935 expr7805), (.mul expr7935 expr7871),
  (.mul expr7935 expr7851), (.mul expr7935 expr7933),
  (.mul expr7935 expr7935), (.mul expr8039 .one),
  (.mul expr8039 expr7714), (.mul expr8039 expr7737),
  (.mul expr8039 expr7782), (.mul expr8039 expr7805),
  (.mul expr8039 expr7871), (.mul expr8039 expr7851),
  (.mul expr8039 expr7933), (.mul expr8039 expr7935),
  (.mul expr8050 .one), (.mul expr8050 expr7714),
  (.mul expr8050 expr7737), (.mul expr8050 expr7782),
  (.mul expr8050 expr7805), (.mul expr8050 expr7871),
  (.mul expr8050 expr7851), (.mul expr8050 expr7933),
  (.mul expr8050 expr7935), (.mul expr8060 .one)]
def expr8070 : Term Entry := (.sub (.sub .one (.atom entry1361)) (.atom entry1337))
def traceRows2182 : List (Term Entry) := [
  (.mul expr8060 expr7714), (.mul expr8060 expr7737),
  (.mul expr8060 expr7782), (.mul expr8060 expr7805),
  (.mul expr8060 expr7871), (.mul expr8060 expr7851),
  (.mul expr8060 expr7933), (.mul expr8060 expr7935),
  (.mul expr8070 .one), (.mul expr8070 expr7714),
  (.mul expr8070 expr7737), (.mul expr8070 expr7782),
  (.mul expr8070 expr7805), (.mul expr8070 expr7871),
  (.mul expr8070 expr7851), (.mul expr8070 expr7933),
  (.mul expr8070 expr7935), (.mul expr7871 .one),
  (.mul expr7871 expr7714), (.mul expr7871 expr7737),
  (.mul expr7871 expr7782), (.mul expr7871 expr7805),
  (.mul expr7871 expr7871), (.mul expr7871 expr7851)]
def expr8091 : Term Entry := (.mul expr7953 (.arg (.name .T1)))
def expr8095 : Term Entry := (.sub expr7874 (.div (.add (.mul (.mul expr7942 expr7960) (.atom entry1336)) (.mul expr8091 (.atom entry1337))) (.mul expr13 (.arg (.name .m)))))
def expr8107 : Term Entry := (.sub (.add expr7945 expr7955) (.arg (.name .awayMin)))
def expr8125 : Term Entry := (.mul (.sub (.arg (.name .m)) .one) .zero)
def expr8143 : Term Entry := (.add (.mul (.sub .one (.arg (.name .Bt))) (.div (.add (.mul (.mul (.arg (.name .m)) (.sub .one (.pow (.arg (.name .dm)) 1))) (.atom entry1349)) (.mul (.sub (.sub (.mul (.arg (.name .m)) (.pow (.arg (.name .dm)) 1)) .one) expr8125) (.atom entry1336))) (.sub (.arg (.name .m)) .one))) (.mul (.arg (.name .Bt)) (.div (.add (.mul (.mul (.arg (.name .m)) (.sub .one (.pow (.arg (.name .fm)) 1))) (.atom entry1350)) (.mul (.sub (.sub (.mul (.arg (.name .m)) (.pow (.arg (.name .fm)) 1)) .one) expr8125) (.atom entry1337))) (.sub (.arg (.name .m)) .one))))
def expr8148 : Term Entry := (.sub (.arg (.name .Bt)) (.mul (.add .one (.div (.div .one (.arg (.name .m))) (.nat 2))) (.atom entry1347)))
def expr8151 : Term Entry := (.div (.arg (.name .E)) (.mul (.add (.arg (.name .m)) .one) (.arg (.name .b))))
def expr8155 : Term Entry := (.sub .one (.mul (.mul (.arg (.name .B)) (.div .one (.arg (.name .m)))) (.div .one (.arg (.name .r)))))
def expr8157 : Term Entry := (.sub expr7867 (.mul (.div expr8151 expr13) expr8155))
def expr8161 : Term Entry := (.mul (.div expr8151 expr13) (.div (.sub .one (.arg (.name .b))) (.sub .one (.arg (.name .fk)))))
def expr8164 : Term Entry := (.div (.sub .one (.arg (.name .bt))) (.arg (.name .bt)))
def expr8167 : Term Entry := (.mul (.arg (.name .m)) (.sub .one (.arg (.name .newUpper))))
def expr8172 : Term Entry := (.mul (.add (.arg (.name .m)) .one) (.sub (.arg (.name .r)) .one))
def expr8174 : Term Entry := (.sub .one (.div (.arg (.rank .prev)) expr8172))
def expr8175 : Term Entry := (.div (.sub (.mul .one (.atom entry1349)) .zero) expr8174)
def expr8181 : Term Entry := (.sub (.sub (.mul (.arg (.name .m)) (.arg (.name .newUpper))) .one) (.mul (.sub (.arg (.name .m)) .one) (.arg (.name .dk))))
def expr8184 : Term Entry := (.div (.sub (.add (.atom entry1336) expr8174) .one) expr8174)
def expr8192 : Term Entry := (.mul (.arg (.name .m)) (.sub .one (.arg (.name .newLower))))
def expr8197 : Term Entry := (.sub .one (.div (.arg (.rank .two)) expr8172))
def expr8198 : Term Entry := (.div (.sub (.mul .one (.atom entry1350)) .zero) expr8197)
def expr8203 : Term Entry := (.sub (.sub (.mul (.arg (.name .m)) (.arg (.name .newLower))) .one) (.mul (.sub (.arg (.name .m)) .one) (.arg (.name .fk))))
def expr8206 : Term Entry := (.div (.sub (.add (.atom entry1337) expr8197) .one) expr8197)
def expr8214 : Term Entry := (.sub (.add expr8157 (.mul expr8161 (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8175) (.mul expr8181 (.mul .one expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8198) (.mul expr8203 (.mul .one expr8206))) (.sub (.arg (.name .m)) .one))))) (.atom entry1359))
def traceRows2206 : List (Term Entry) := [
  (.mul expr7871 expr7933), (.mul expr7871 expr7935),
  (.mul expr8095 .one), (.mul expr8095 expr7714),
  (.mul expr8095 expr7737), (.mul expr8095 expr7782),
  (.mul expr8095 expr7805), (.mul expr8095 expr7871),
  (.mul expr8095 expr7851), (.mul expr8095 expr7933),
  (.mul expr8095 expr7935), (.mul expr8107 .one),
  (.mul expr8107 expr7714), (.mul expr8107 expr7737),
  (.mul expr8107 expr7782), (.mul expr8107 expr7805),
  (.mul expr8107 expr7871), (.mul expr8107 expr7851),
  (.mul expr8107 expr7933), (.mul expr8107 expr7935),
  (.atom entry1347), (.sub expr8143 (.atom entry1347)),
  expr8148, expr8214]
def expr8221 : Term Entry := (.add expr8157 (.mul expr8161 (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8175)) (.mul (.sub .one (.arg (.name .fk))) expr8198))))
def expr8224 : Term Entry := (.sub (.atom entry1338) (.atom entry1351))
def expr8226 : Term Entry := (.sub (.atom entry1339) (.atom entry1352))
def expr8230 : Term Entry := (.div expr8172 (.arg (.name .r)))
def expr8234 : Term Entry := (.div expr8172 (.arg (.rank .prev)))
def expr8243 : Term Entry := (.sub (.atom entry34) (.atom entry47))
def expr8247 : Term Entry := (.sub (.atom entry246) (.atom entry259))
def expr8251 : Term Entry := (.sub (.sub (.mul expr7867 expr8224) expr8226) (.add (.mul expr8151 (.sub (.mul expr8155 (.div expr8224 expr13)) (.add (.mul (.sub .one (.arg (.name .B))) (.mul expr8230 (.atom entry72))) (.mul (.mul (.arg (.name .B)) expr220) (.mul expr8234 (.atom entry92)))))) (.add (.mul (.mul expr7942 expr7960) expr8243) (.mul expr8091 expr8247))))
def expr8255 : Term Entry := (.div (.sub (.mul (.div expr8224 expr13) (.atom entry1349)) expr8243) expr8174)
def expr8260 : Term Entry := (.div (.sub (.mul (.div expr8224 expr13) (.atom entry1350)) expr8247) expr8197)
def expr8265 : Term Entry := (.add (.mul (.sub .one (.arg (.name .fk))) (.mul expr8230 (.atom entry72))) (.mul (.arg (.name .fk)) (.mul expr8234 (.atom entry92))))
def expr8267 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8255)) (.mul (.sub .one (.arg (.name .fk))) expr8260)) expr8265))
def expr8282 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8255) (.mul expr8181 (.mul (.div expr8224 expr13) expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8260) (.mul expr8203 (.mul (.div expr8224 expr13) expr8206))) (.sub (.arg (.name .m)) .one))) expr8265))
def expr8288 : Term Entry := (.div (.div expr8226 expr13) expr8172)
def expr8289 : Term Entry := (.div (.mul expr8230 (.atom entry72)) expr8172)
def expr8292 : Term Entry := (.mul (.arg (.name .r)) (.sub (.div (.mul expr8230 (.atom entry73)) expr8172) (.mul expr8288 expr8289)))
def expr8293 : Term Entry := (.add (.atom entry1359) (.mul (.neg expr7858) expr7851))
def expr8299 : Term Entry := (.div (.div expr7888 expr13) expr8172)
def expr8302 : Term Entry := (.mul (.arg (.name .r)) (.sub (.div (.mul expr8230 (.atom entry74)) expr8172) (.mul expr8299 expr8289)))
def expr8305 : Term Entry := (.add (.neg (.arg (.name .Ju))) (.mul (.neg expr7858) expr7851))
def expr8317 : Term Entry := (.div (.mul expr8234 (.sub (.atom entry78) (.atom entry81))) expr8172)
def expr8320 : Term Entry := (.mul (.arg (.rank .prev)) (.sub (.div (.mul expr8234 (.sub (.atom entry79) (.atom entry82))) expr8172) (.mul expr8288 expr8317)))
def expr8329 : Term Entry := (.mul (.arg (.rank .prev)) (.sub (.div (.mul expr8234 (.sub (.atom entry80) (.atom entry83))) expr8172) (.mul expr8299 expr8317)))
def expr8339 : Term Entry := (.div (.mul expr8234 (.atom entry92)) expr8172)
def expr8342 : Term Entry := (.mul (.arg (.rank .prev)) (.sub (.div (.mul expr8234 (.atom entry99)) expr8172) (.mul expr8288 expr8339)))
def expr8349 : Term Entry := (.mul (.arg (.rank .prev)) (.sub (.div (.mul expr8234 (.atom entry103)) expr8172) (.mul expr8299 expr8339)))
def expr8353 : Term Entry := (.div expr8172 (.arg (.rank .two)))
def expr8363 : Term Entry := (.div (.mul expr8353 (.sub (.atom entry119) (.atom entry133))) expr8172)
def expr8366 : Term Entry := (.mul (.arg (.rank .two)) (.sub (.div (.mul expr8353 (.sub (.atom entry126) (.atom entry149))) expr8172) (.mul expr8288 expr8363)))
def expr8375 : Term Entry := (.mul (.arg (.rank .two)) (.sub (.div (.mul expr8353 (.sub (.atom entry130) (.atom entry155))) expr8172) (.mul expr8299 expr8363)))
def expr8388 : Term Entry := (.add (.mul (.mul (.nat 2) expr7869) (.atom entry1358)) (.mul (.mul (.pow (.sub (.arg (.name .Cu)) expr7869) 2) (.mul expr13 (.arg (.name .m)))) expr7851))
def expr8390 : Term Entry := (.mul (.mul expr13 (.arg (.name .m))) (.add .one expr7858))
def expr8393 : Term Entry := (.sub (.atom entry1358) (.mul expr8390 (.pow (.arg (.name .Cu)) 2)))
def expr8398 : Term Entry := (.mul (.mul (.pow (.arg (.name .Cu)) 2) (.mul expr13 (.arg (.name .m)))) expr7851)
def expr8400 : Term Entry := (.sub (.atom entry1358) (.mul (.mul expr13 (.arg (.name .m))) (.pow (.arg (.name .Cu)) 2)))
def expr8411 : Term Entry := (.add (.mul (.mul (.nat 2) (.mul (.neg expr7858) expr7867)) (.atom entry1358)) (.mul (.mul (.pow (.sub expr7867 (.mul (.neg expr7858) expr7867)) 2) (.mul expr13 (.arg (.name .m)))) expr7851))
def expr8414 : Term Entry := (.sub (.atom entry1358) (.mul expr8390 (.pow expr7867 2)))
def traceRows2230 : List (Term Entry) := [
  (.sub expr8221 (.atom entry1359)), (.mul (.div .one (.arg (.name .r))) expr8251),
  (.mul (.div .one (.arg (.name .r))) expr8267), (.mul (.div .one (.arg (.name .r))) expr8282),
  expr8292, (.sub (.mul expr8293 expr8292) expr8302),
  (.sub expr8302 (.mul expr8305 expr8292)), expr8320,
  (.sub (.mul expr8293 expr8320) expr8329), (.sub expr8329 (.mul expr8305 expr8320)),
  (.sub (.mul expr7851 (.atom entry47)) (.atom entry62)), expr8342,
  (.sub (.mul expr8293 expr8342) expr8349), (.sub expr8349 (.mul expr8305 expr8342)),
  expr8366, (.sub (.mul expr8293 expr8366) expr8375),
  (.sub expr8375 (.mul expr8305 expr8366)), (.sub (.mul expr7851 (.atom entry259)) (.atom entry274)),
  (.sub (.add expr8388 (.mul (.atom entry1348) expr8393)) (.atom entry1341)), (.sub (.add expr8398 (.mul (.atom entry1348) expr8400)) (.atom entry1341)),
  (.sub (.add expr8411 (.mul (.atom entry1348) expr8414)) (.atom entry1341)), (.mul expr7873 expr7853),
  (.mul expr7782 expr7875), (.mul expr7782 expr7876)]
def expr8440 : Term Entry := (.sub (.atom entry1341) (.atom entry1354))
def expr8447 : Term Entry := (.pow (.mul (.neg expr7858) expr7851) 2)
def expr8450 : Term Entry := (.add (.sub expr8440 (.mul (.mul (.nat 3) (.mul (.neg expr7858) expr7851)) expr7888)) (.mul (.mul (.nat 2) expr8447) expr8226))
def expr8464 : Term Entry := (.sub (.atom entry1342) (.atom entry1355))
def expr8476 : Term Entry := (.sub (.add (.sub expr8464 (.mul (.mul (.nat 4) (.mul (.neg expr7858) expr7851)) expr8440)) (.mul (.mul (.nat 6) expr8447) expr7888)) (.mul (.mul (.nat 3) (.pow (.mul (.neg expr7858) expr7851) 3)) expr8226))
def expr8484 : Term Entry := (.sub (.sub (.atom entry1181) (.mul (.arg (.name .D)) (.atom entry357))) (.mul (.arg (.name .E)) (.atom entry380)))
def expr8491 : Term Entry := (.sub (.sub (.atom entry1044) (.mul (.arg (.name .D)) (.atom entry291))) (.mul (.arg (.name .E)) (.atom entry314)))
def expr8498 : Term Entry := (.sub (.sub (.atom entry725) (.mul (.arg (.name .E)) (.atom entry91))) (.mul (.arg (.name .T1)) (.atom entry118)))
def expr8504 : Term Entry := (.sub (.sub (.atom entry863) (.mul (.arg (.name .E)) (.atom entry106))) (.mul (.arg (.name .T1)) (.atom entry133)))
def expr8512 : Term Entry := (.sub (.sub (.atom entry711) (.mul (.arg (.name .E)) (.atom entry87))) (.mul (.arg (.name .T1)) (.atom entry114)))
def expr8518 : Term Entry := (.sub (.arg (.name .vHi)) expr7891)
def traceRows2254 : List (Term Entry) := [
  (.mul expr7805 expr7875), (.mul expr7805 expr7876),
  (.sub (.add expr8388 (.mul (.atom entry1359) expr8393)) (.atom entry1341)), (.sub (.add expr8398 (.mul (.atom entry1359) expr8400)) (.atom entry1341)),
  (.sub (.add expr8411 (.mul (.atom entry1359) expr8414)) (.atom entry1341)), (.mul expr7878 (.sub expr7851 (.atom entry1359))),
  (.mul expr7782 expr7880), (.mul expr7782 expr7881),
  (.mul expr7805 expr7880), (.mul expr7805 expr7881),
  (.sub (.mul (.atom entry1359) expr7888) expr8440), (.sub (.mul expr8221 expr7888) expr8440),
  (.add expr8450 (.mul (.arg (.name .Ju)) expr7891)), (.sub (.mul expr7878 expr7891) expr8450),
  (.sub (.add (.mul (.sub (.sub (.atom entry1359) (.arg (.name .Ju))) (.mul (.nat 2) (.mul (.neg expr7858) expr7851))) expr8450) (.mul (.mul expr7878 (.add (.arg (.name .Ju)) (.mul (.neg expr7858) expr7851))) expr7891)) expr8476), (.mul (.mul .one .one) expr8484),
  (.mul (.mul .one .one) expr8491), (.sub (.mul (.mul .one .one) expr8498) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul (.mul .one .one) expr8504)) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one .one) expr8512))))),
  (.mul expr8518 expr7891), (.mul (.sub expr8518 (.mul expr8390 (.pow expr7851 2))) expr7891),
  (.mul (.mul expr7871 expr7853) expr7891), (.mul expr7935 expr7891),
  (.mul expr7933 expr7891), (.mul expr7902 expr7891)]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows11

/- Erdos1020General/CodeRows12.lean -/
section FileCodeRows12
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def traceRows2278 : List (Term Entry) := [
  (.mul expr7871 expr7887), (.mul expr7851 expr7887)]
def traceRows : List (Term Entry) :=
  traceRows2062 ++ traceRows2086 ++ traceRows2110 ++ traceRows2134 ++ traceRows2158 ++
  traceRows2182 ++ traceRows2206 ++ traceRows2230 ++ traceRows2254 ++ traceRows2278
def expr8535 : Term Entry := (.div (.add (.atom entry1353) (.atom entry1353)) (.nat 2))
def expr8537 : Term Entry := (.div (.add (.atom entry1354) (.atom entry1354)) (.nat 2))
def expr8539 : Term Entry := (.div (.add (.atom entry1355) (.atom entry1355)) (.nat 2))
def expr8546 : Term Entry := (.add (.arg (.name .Cu)) expr7869)
def expr8549 : Term Entry := (.mul (.arg (.name .Cu)) expr7869)
def expr8551 : Term Entry := (.sub (.sub (.mul expr8546 (.atom entry1352)) (.atom entry1353)) (.mul expr8549 (.atom entry1351)))
def expr8557 : Term Entry := (.sub (.sub (.mul expr8546 (.atom entry1353)) (.atom entry1354)) (.mul expr8549 (.atom entry1352)))
def expr8563 : Term Entry := (.sub (.sub (.mul expr8546 (.atom entry1354)) (.atom entry1355)) (.mul expr8549 (.atom entry1353)))
def expr8565 : Term Entry := (.div (.add expr8563 expr8563) (.nat 2))
def expr8569 : Term Entry := (.sub (.sub (.mul expr8546 (.atom entry1355)) (.atom entry1356)) (.mul expr8549 (.atom entry1354)))
def expr8575 : Term Entry := (.sub (.sub (.mul expr8546 (.atom entry1356)) (.atom entry1357)) (.mul expr8549 (.atom entry1355)))
def expr8579 : Term Entry := (.sub (.mul (.arg (.name .Cu)) (.atom entry1351)) (.atom entry1352))
def expr8583 : Term Entry := (.sub (.mul (.arg (.name .Cu)) (.atom entry1352)) (.atom entry1353))
def expr8587 : Term Entry := (.sub (.mul (.arg (.name .Cu)) (.atom entry1353)) (.atom entry1354))
def expr8589 : Term Entry := (.div (.add expr8587 expr8587) (.nat 2))
def expr8591 : Term Entry := (.sub (.mul (.arg (.name .Cu)) (.atom entry1354)) (.atom entry1355))
def expr8595 : Term Entry := (.sub (.mul (.arg (.name .Cu)) (.atom entry1355)) (.atom entry1356))
def expr8599 : Term Entry := (.sub (.atom entry1352) (.mul expr7869 (.atom entry1351)))
def expr8603 : Term Entry := (.sub (.atom entry1353) (.mul expr7869 (.atom entry1352)))
def traceBlocks2280 : List (Term Entry) := [
  (.div (.add (.atom entry1351) (.atom entry1351)) (.nat 2)), (.div (.add (.atom entry1352) (.atom entry1352)) (.nat 2)),
  expr8535, expr8535,
  expr8537, expr8539,
  expr8537, expr8539,
  (.div (.add (.atom entry1356) (.atom entry1356)) (.nat 2)), (.div (.add (.atom entry1357) (.atom entry1357)) (.nat 2)),
  (.div (.add expr8551 expr8551) (.nat 2)), (.div (.add expr8557 expr8557) (.nat 2)),
  expr8565, expr8565,
  (.div (.add expr8569 expr8569) (.nat 2)), (.div (.add expr8575 expr8575) (.nat 2)),
  (.div (.add expr8579 expr8579) (.nat 2)), (.div (.add expr8583 expr8583) (.nat 2)),
  expr8589, expr8589,
  (.div (.add expr8591 expr8591) (.nat 2)), (.div (.add expr8595 expr8595) (.nat 2)),
  (.div (.add expr8599 expr8599) (.nat 2)), (.div (.add expr8603 expr8603) (.nat 2))]
def expr8607 : Term Entry := (.sub (.atom entry1354) (.mul expr7869 (.atom entry1353)))
def expr8609 : Term Entry := (.div (.add expr8607 expr8607) (.nat 2))
def expr8611 : Term Entry := (.sub (.atom entry1355) (.mul expr7869 (.atom entry1354)))
def expr8615 : Term Entry := (.sub (.atom entry1356) (.mul expr7869 (.atom entry1355)))
def expr8623 : Term Entry := (.div (.add expr8464 expr8464) (.nat 2))
def expr8624 : Term Entry := (.sub (.atom entry1343) (.atom entry1356))
def expr8627 : Term Entry := (.sub (.atom entry1344) (.atom entry1357))
def expr8630 : Term Entry := (.add (.arg (.name .Cu)) (.neg (.arg (.name .Ju))))
def expr8633 : Term Entry := (.mul (.arg (.name .Cu)) (.neg (.arg (.name .Ju))))
def expr8635 : Term Entry := (.sub (.sub (.mul expr8630 expr8440) expr8464) (.mul expr8633 expr7888))
def expr8641 : Term Entry := (.sub (.sub (.mul expr8630 expr8464) expr8624) (.mul expr8633 expr8440))
def expr8647 : Term Entry := (.sub (.sub (.mul expr8630 expr8624) expr8627) (.mul expr8633 expr8464))
def expr8651 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr7888) expr8440)
def expr8655 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr8440) expr8464)
def expr8659 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr8464) expr8624)
def expr8663 : Term Entry := (.sub expr8440 (.mul (.neg (.arg (.name .Ju))) expr7888))
def expr8667 : Term Entry := (.sub expr8464 (.mul (.neg (.arg (.name .Ju))) expr8440))
def expr8671 : Term Entry := (.sub expr8624 (.mul (.neg (.arg (.name .Ju))) expr8464))
def expr8674 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8224)
def expr8677 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8226)
def expr8680 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr7888)
def expr8682 : Term Entry := (.div (.add expr8680 expr8680) (.nat 2))
def expr8683 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8440)
def expr8685 : Term Entry := (.div (.add expr8683 expr8683) (.nat 2))
def traceBlocks2304 : List (Term Entry) := [
  expr8609, expr8609,
  (.div (.add expr8611 expr8611) (.nat 2)), (.div (.add expr8615 expr8615) (.nat 2)),
  (.div (.add expr7888 expr7888) (.nat 2)), (.div (.add expr8440 expr8440) (.nat 2)),
  expr8623, expr8623,
  (.div (.add expr8624 expr8624) (.nat 2)), (.div (.add expr8627 expr8627) (.nat 2)),
  (.div (.add expr8635 expr8635) (.nat 2)), (.div (.add expr8641 expr8641) (.nat 2)),
  (.div (.add expr8647 expr8647) (.nat 2)), (.div (.add expr8651 expr8651) (.nat 2)),
  (.div (.add expr8655 expr8655) (.nat 2)), (.div (.add expr8659 expr8659) (.nat 2)),
  (.div (.add expr8663 expr8663) (.nat 2)), (.div (.add expr8667 expr8667) (.nat 2)),
  (.div (.add expr8671 expr8671) (.nat 2)), (.div (.add expr8674 expr8674) (.nat 2)),
  (.div (.add expr8677 expr8677) (.nat 2)), expr8682,
  expr8682, expr8685]
def expr8686 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8464)
def expr8688 : Term Entry := (.div (.add expr8686 expr8686) (.nat 2))
def expr8689 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8624)
def expr8692 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8627)
def expr8699 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub (.sub (.mul expr8630 expr8226) expr7888) (.mul expr8633 expr8224)))
def expr8706 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub (.sub (.mul expr8630 expr7888) expr8440) (.mul expr8633 expr8226)))
def expr8709 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8635)
def expr8711 : Term Entry := (.div (.add expr8709 expr8709) (.nat 2))
def expr8712 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8641)
def expr8715 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8647)
def expr8723 : Term Entry := (.sub (.sub (.mul (.add expr7867 expr7869) (.atom entry1352)) (.atom entry1353)) (.mul (.mul expr7867 expr7869) (.atom entry1351)))
def expr8729 : Term Entry := (.sub (.sub (.mul (.add expr7867 expr7869) (.atom entry1353)) (.atom entry1354)) (.mul (.mul expr7867 expr7869) (.atom entry1352)))
def expr8735 : Term Entry := (.sub (.sub (.mul (.add expr7867 expr7869) (.atom entry1354)) (.atom entry1355)) (.mul (.mul expr7867 expr7869) (.atom entry1353)))
def expr8737 : Term Entry := (.div (.add expr8735 expr8735) (.nat 2))
def expr8741 : Term Entry := (.sub (.sub (.mul (.add expr7867 expr7869) (.atom entry1355)) (.atom entry1356)) (.mul (.mul expr7867 expr7869) (.atom entry1354)))
def expr8747 : Term Entry := (.sub (.sub (.mul (.add expr7867 expr7869) (.atom entry1356)) (.atom entry1357)) (.mul (.mul expr7867 expr7869) (.atom entry1355)))
def expr8772 : Term Entry := (.add (.mul (.sub .one (.arg (.name .Bt))) (.div (.add (.mul (.mul (.arg (.name .m)) (.sub .one (.pow (.arg (.name .dm)) 2))) (.atom entry1349)) (.mul (.sub (.sub (.mul (.arg (.name .m)) (.pow (.arg (.name .dm)) 2)) .one) expr8125) (.atom entry1336))) (.sub (.arg (.name .m)) .one))) (.mul (.arg (.name .Bt)) (.div (.add (.mul (.mul (.arg (.name .m)) (.sub .one (.pow (.arg (.name .fm)) 2))) (.atom entry1350)) (.mul (.sub (.sub (.mul (.arg (.name .m)) (.pow (.arg (.name .fm)) 2)) .one) expr8125) (.atom entry1337))) (.sub (.arg (.name .m)) .one))))
def traceBlocks2328 : List (Term Entry) := [
  expr8688, expr8685,
  expr8688, (.div (.add expr8689 expr8689) (.nat 2)),
  (.div (.add expr8692 expr8692) (.nat 2)), (.div (.add expr8699 expr8699) (.nat 2)),
  (.div (.add expr8706 expr8706) (.nat 2)), expr8711,
  expr8711, (.div (.add expr8712 expr8712) (.nat 2)),
  (.div (.add expr8715 expr8715) (.nat 2)), (.div (.add expr8723 expr8723) (.nat 2)),
  (.div (.add expr8729 expr8729) (.nat 2)), expr8737,
  expr8737, (.div (.add expr8741 expr8741) (.nat 2)),
  (.div (.add expr8747 expr8747) (.nat 2)), expr7335,
  expr7337, expr7339,
  expr8535, expr8537,
  expr8535, (.div (.add expr8772 expr8772) (.nat 2))]
def expr8788 : Term Entry := (.mul (.pow (.mul (.div .one (.arg (.name .m))) (.arg (.name .amplitude))) 2) (.div (.sub .one (.arg (.name .baseRate))) (.arg (.name .baseRate))))
def expr8791 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.div .one (.arg (.name .r))))
def expr8795 : Term Entry := (.mul .one (.div .one (.arg (.name .r))))
def expr8805 : Term Entry := (.sub (.atom entry40) (.atom entry62))
def expr8808 : Term Entry := (.sub (.atom entry252) (.atom entry274))
def expr8812 : Term Entry := (.sub (.sub (.mul expr7867 expr8226) expr7888) (.add (.mul expr8151 (.sub (.mul expr8155 (.div expr8226 expr13)) (.add (.mul (.sub .one (.arg (.name .B))) (.mul expr8230 (.atom entry73))) (.mul (.mul (.arg (.name .B)) expr220) (.mul expr8234 (.atom entry99)))))) (.add (.mul (.mul expr7942 expr7960) expr8805) (.mul expr8091 expr8808))))
def expr8814 : Term Entry := (.mul (.div .one (.arg (.name .r))) .one)
def expr8828 : Term Entry := (.sub (.atom entry44) (.atom entry68))
def expr8832 : Term Entry := (.sub (.atom entry256) (.atom entry280))
def expr8836 : Term Entry := (.sub (.sub (.mul expr7867 expr7888) expr8440) (.add (.mul expr8151 (.sub (.mul expr8155 (.div expr7888 expr13)) (.add (.mul (.sub .one (.arg (.name .B))) (.mul expr8230 (.atom entry74))) (.mul (.mul (.arg (.name .B)) expr220) (.mul expr8234 (.atom entry103)))))) (.add (.mul (.mul expr7942 expr7960) expr8828) (.mul expr8091 expr8832))))
def expr8859 : Term Entry := (.sub (.atom entry45) (.atom entry70))
def expr8863 : Term Entry := (.sub (.atom entry257) (.atom entry282))
def expr8868 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.mul expr7867 expr8440) expr8464) (.add (.mul expr8151 (.sub (.mul expr8155 (.div expr8440 expr13)) (.add (.mul (.sub .one (.arg (.name .B))) (.mul expr8230 (.atom entry75))) (.mul (.mul (.arg (.name .B)) expr220) (.mul expr8234 (.atom entry104)))))) (.add (.mul (.mul expr7942 expr7960) expr8859) (.mul expr8091 expr8863)))))
def expr8886 : Term Entry := (.sub (.atom entry46) (.atom entry71))
def expr8890 : Term Entry := (.sub (.atom entry258) (.atom entry283))
def expr8895 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.mul expr7867 expr8464) expr8624) (.add (.mul expr8151 (.sub (.mul expr8155 (.div expr8464 expr13)) (.add (.mul (.sub .one (.arg (.name .B))) (.mul expr8230 (.atom entry76))) (.mul (.mul (.arg (.name .B)) expr220) (.mul expr8234 (.atom entry105)))))) (.add (.mul (.mul expr7942 expr7960) expr8886) (.mul expr8091 expr8890)))))
def expr8903 : Term Entry := (.div (.sub (.mul (.div expr8226 expr13) (.atom entry1349)) expr8805) expr8174)
def expr8908 : Term Entry := (.div (.sub (.mul (.div expr8226 expr13) (.atom entry1350)) expr8808) expr8197)
def expr8913 : Term Entry := (.add (.mul (.sub .one (.arg (.name .fk))) (.mul expr8230 (.atom entry73))) (.mul (.arg (.name .fk)) (.mul expr8234 (.atom entry99))))
def expr8915 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8903)) (.mul (.sub .one (.arg (.name .fk))) expr8908)) expr8913))
def expr8922 : Term Entry := (.div (.sub (.mul (.div expr7888 expr13) (.atom entry1349)) expr8828) expr8174)
def expr8927 : Term Entry := (.div (.sub (.mul (.div expr7888 expr13) (.atom entry1350)) expr8832) expr8197)
def expr8932 : Term Entry := (.add (.mul (.sub .one (.arg (.name .fk))) (.mul expr8230 (.atom entry74))) (.mul (.arg (.name .fk)) (.mul expr8234 (.atom entry103))))
def expr8934 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8922)) (.mul (.sub .one (.arg (.name .fk))) expr8927)) expr8932))
def expr8944 : Term Entry := (.div (.sub (.mul (.div expr8440 expr13) (.atom entry1349)) expr8859) expr8174)
def expr8949 : Term Entry := (.div (.sub (.mul (.div expr8440 expr13) (.atom entry1350)) expr8863) expr8197)
def expr8954 : Term Entry := (.add (.mul (.sub .one (.arg (.name .fk))) (.mul expr8230 (.atom entry75))) (.mul (.arg (.name .fk)) (.mul expr8234 (.atom entry104))))
def expr8957 : Term Entry := (.mul (.mul .one .one) (.mul expr13 (.sub (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8944)) (.mul (.sub .one (.arg (.name .fk))) expr8949)) expr8954)))
def expr8962 : Term Entry := (.div (.sub (.mul (.div expr8464 expr13) (.atom entry1349)) expr8886) expr8174)
def expr8967 : Term Entry := (.div (.sub (.mul (.div expr8464 expr13) (.atom entry1350)) expr8890) expr8197)
def expr8972 : Term Entry := (.add (.mul (.sub .one (.arg (.name .fk))) (.mul expr8230 (.atom entry76))) (.mul (.arg (.name .fk)) (.mul expr8234 (.atom entry105))))
def expr8975 : Term Entry := (.mul (.mul .one .one) (.mul expr13 (.sub (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8962)) (.mul (.sub .one (.arg (.name .fk))) expr8967)) expr8972)))
def expr8994 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8903) (.mul expr8181 (.mul (.div expr8226 expr13) expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8908) (.mul expr8203 (.mul (.div expr8226 expr13) expr8206))) (.sub (.arg (.name .m)) .one))) expr8913))
def expr9012 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8922) (.mul expr8181 (.mul (.div expr7888 expr13) expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8927) (.mul expr8203 (.mul (.div expr7888 expr13) expr8206))) (.sub (.arg (.name .m)) .one))) expr8932))
def expr9034 : Term Entry := (.mul (.mul .one .one) (.mul expr13 (.sub (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8944) (.mul expr8181 (.mul (.div expr8440 expr13) expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8949) (.mul expr8203 (.mul (.div expr8440 expr13) expr8206))) (.sub (.arg (.name .m)) .one))) expr8954)))
def expr9051 : Term Entry := (.mul (.mul .one .one) (.mul expr13 (.sub (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8962) (.mul expr8181 (.mul (.div expr8464 expr13) expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8967) (.mul expr8203 (.mul (.div expr8464 expr13) expr8206))) (.sub (.arg (.name .m)) .one))) expr8972)))
def expr9059 : Term Entry := (.sub (.sub (.mul expr7867 (.atom entry1351)) (.atom entry1352)) (.add (.mul (.mul expr7942 expr7960) (.atom entry47)) (.mul expr8091 (.atom entry259))))
def traceBlocks2352 : List (Term Entry) := [
  (.div (.add (.atom entry1347) (.atom entry1347)) (.nat 2)), (.div (.add .one .one) (.nat 2)),
  (.div (.add expr8148 expr8148) (.nat 2)), (.div (.add .zero .zero) (.nat 2)),
  (.div (.add expr8788 expr8788) (.nat 2)), (.div (.add (.mul expr8791 expr8251) (.mul expr8791 expr8251)) (.nat 2)),
  (.div (.add (.mul expr8795 expr8812) (.mul expr8814 expr8812)) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr8836) (.mul (.mul .one .one) expr8836)) (.nat 2)),
  (.div (.add (.mul expr8795 expr8836) (.mul expr8814 expr8836)) (.nat 2)), (.div (.add expr8868 expr8868) (.nat 2)),
  (.div (.add expr8895 expr8895) (.nat 2)), (.div (.add (.mul expr8791 expr8267) (.mul expr8791 expr8267)) (.nat 2)),
  (.div (.add (.mul expr8795 expr8915) (.mul expr8814 expr8915)) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr8934) (.mul (.mul .one .one) expr8934)) (.nat 2)),
  (.div (.add (.mul expr8795 expr8934) (.mul expr8814 expr8934)) (.nat 2)), (.div (.add expr8957 expr8957) (.nat 2)),
  (.div (.add expr8975 expr8975) (.nat 2)), (.div (.add (.mul expr8791 expr8282) (.mul expr8791 expr8282)) (.nat 2)),
  (.div (.add (.mul expr8795 expr8994) (.mul expr8814 expr8994)) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr9012) (.mul (.mul .one .one) expr9012)) (.nat 2)),
  (.div (.add (.mul expr8795 expr9012) (.mul expr8814 expr9012)) (.nat 2)), (.div (.add expr9034 expr9034) (.nat 2)),
  (.div (.add expr9051 expr9051) (.nat 2)), (.div (.add expr9059 expr9059) (.nat 2))]
def expr9067 : Term Entry := (.sub (.sub (.mul expr7867 (.atom entry1352)) (.atom entry1353)) (.add (.mul (.mul expr7942 expr7960) (.atom entry62)) (.mul expr8091 (.atom entry274))))
def expr9075 : Term Entry := (.sub (.sub (.mul expr7867 (.atom entry1353)) (.atom entry1354)) (.add (.mul (.mul expr7942 expr7960) (.atom entry68)) (.mul expr8091 (.atom entry280))))
def expr9079 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr9059) expr9067)
def expr9083 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr9067) expr9075)
def expr9092 : Term Entry := (.sub (.sub (.mul expr7867 (.atom entry1354)) (.atom entry1355)) (.add (.mul (.mul expr7942 expr7960) (.atom entry70)) (.mul expr8091 (.atom entry282))))
def expr9093 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr9075) expr9092)
def expr9097 : Term Entry := (.sub expr9067 (.mul (.atom entry1348) expr9059))
def expr9101 : Term Entry := (.sub expr9075 (.mul (.atom entry1348) expr9067))
def expr9105 : Term Entry := (.sub expr9092 (.mul (.atom entry1348) expr9075))
def expr9116 : Term Entry := (.mul (.mul expr13 (.arg (.name .m))) (.sub .one (.div (.div .one (.arg (.name .r))) expr7360)))
def expr9124 : Term Entry := (.div (.sub (.mul (.mul (.arg (.name .b)) (.mul expr13 (.arg (.name .m)))) expr7851) (.mul (.arg (.name .B)) (.atom entry0))) (.sub .one (.arg (.name .B))))
def expr9134 : Term Entry := (.mul (.arg (.name .D)) (.atom entry190))
def expr9141 : Term Entry := (.mul (.arg (.name .D)) (.sub (.nat 0) (.div .one expr7360)))
def expr9143 : Term Entry := (.div (.mul expr9141 expr9124) expr9116)
def expr9144 : Term Entry := (.sub (.div (.sub (.mul (.arg (.name .b)) (.mul (.arg (.name .D)) (.sub (.atom entry194) expr28))) (.mul (.arg (.name .B)) expr9134)) (.sub .one (.arg (.name .B)))) expr9143)
def expr9148 : Term Entry := (.sub (.mul (.arg (.name .D)) (.sub (.atom entry77) (.atom entry697))) expr9143)
def expr9150 : Term Entry := (.add expr9144 (.mul (.arg (.name .lo)) expr9148))
def expr9154 : Term Entry := (.div (.mul expr9141 (.atom entry0)) expr9116)
def expr9159 : Term Entry := (.sub (.mul (.arg (.name .D)) (.sub (.atom entry368) (.atom entry1286))) expr9154)
def expr9161 : Term Entry := (.add (.sub expr9134 expr9154) (.mul (.arg (.name .lo)) expr9159))
def expr9166 : Term Entry := (.div (.sub (.arg (.name .D)) (.arg (.name .Dm))) (.arg (.name .rho)))
def expr9171 : Term Entry := (.div (.mul expr9141 expr9141) expr9116)
def expr9172 : Term Entry := (.sub (.mul (.arg (.name .D)) (.add expr9166 (.mul expr220 (.arg (.name .Fm))))) expr9171)
def expr9175 : Term Entry := (.sub (.mul (.arg (.name .D)) (.sub .one (.arg (.name .D)))) expr9171)
def expr9177 : Term Entry := (.add expr9172 (.mul (.arg (.name .lo)) expr9175))
def expr9185 : Term Entry := (.mul (.arg (.name .E)) (.atom entry201))
def expr9191 : Term Entry := (.mul (.arg (.name .E)) (.sub (.nat 1) (.div .one expr7360)))
def expr9193 : Term Entry := (.div (.mul expr9191 expr9124) expr9116)
def expr9194 : Term Entry := (.sub (.div (.sub (.mul (.arg (.name .b)) (.mul (.arg (.name .E)) (.sub (.atom entry205) expr28))) (.mul (.arg (.name .B)) expr9185)) (.sub .one (.arg (.name .B)))) expr9193)
def expr9197 : Term Entry := (.sub (.mul (.arg (.name .E)) (.sub (.atom entry81) (.atom entry697))) expr9193)
def expr9199 : Term Entry := (.add expr9194 (.mul (.arg (.name .lo)) expr9197))
def traceBlocks2376 : List (Term Entry) := [
  (.div (.add expr9067 expr9067) (.nat 2)), (.div (.add expr9075 expr9075) (.nat 2)),
  (.div (.add expr9079 expr9079) (.nat 2)), (.div (.add expr9083 expr9083) (.nat 2)),
  (.div (.add expr9093 expr9093) (.nat 2)), (.div (.add expr9097 expr9097) (.nat 2)),
  (.div (.add expr9101 expr9101) (.nat 2)), (.div (.add expr9105 expr9105) (.nat 2)),
  (.div (.add expr7891 expr7891) (.nat 2)), (.div (.add expr8450 expr8450) (.nat 2)),
  (.div (.add expr8476 expr8476) (.nat 2)), (.div (.add expr9116 expr9116) (.nat 2)),
  (.div (.add expr9124 expr9124) (.nat 2)), expr294,
  (.div (.add (.atom entry0) (.atom entry0)) (.nat 2)), expr296,
  expr298, expr314,
  expr330, expr336,
  (.div (.add expr9150 expr9150) (.nat 2)), (.div (.add expr9161 expr9161) (.nat 2)),
  (.div (.add expr9177 expr9177) (.nat 2)), (.div (.add expr9199 expr9199) (.nat 2))]
def expr9203 : Term Entry := (.div (.mul expr9191 (.atom entry0)) expr9116)
def expr9208 : Term Entry := (.sub (.mul (.arg (.name .E)) (.sub (.atom entry391) (.atom entry1286))) expr9203)
def expr9210 : Term Entry := (.add (.sub expr9185 expr9203) (.mul (.arg (.name .lo)) expr9208))
def expr9213 : Term Entry := (.mul (.arg (.name .E)) expr9166)
def expr9215 : Term Entry := (.div (.mul expr9191 expr9141) expr9116)
def expr9219 : Term Entry := (.sub (.mul (.arg (.name .E)) (.sub .zero (.arg (.name .D)))) expr9215)
def expr9223 : Term Entry := (.div (.mul expr9141 expr9191) expr9116)
def expr9227 : Term Entry := (.sub (.mul (.arg (.name .D)) (.sub .zero (.arg (.name .E)))) expr9223)
def expr9234 : Term Entry := (.div (.mul expr9191 expr9191) expr9116)
def expr9235 : Term Entry := (.sub (.div expr9213 expr217) expr9234)
def expr9237 : Term Entry := (.sub (.mul (.arg (.name .E)) (.sub .one (.arg (.name .E)))) expr9234)
def expr9239 : Term Entry := (.add expr9235 (.mul (.arg (.name .lo)) expr9237))
def expr9243 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9148) expr9144)
def expr9247 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9159) (.sub expr9134 expr9154))
def expr9251 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9175) expr9172)
def expr9255 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9197) expr9194)
def expr9259 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9208) (.sub expr9185 expr9203))
def expr9269 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9237) expr9235)
def expr9272 : Term Entry := (.mul (.mul .one .one) (.atom entry368))
def expr9282 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry368))
def expr9291 : Term Entry := (.mul (.pow expr7851 2) expr7851)
def expr9293 : Term Entry := (.mul expr7851 (.pow expr7851 2))
def expr9297 : Term Entry := (.mul (.pow expr7851 2) (.pow expr7851 2))
def expr9311 : Term Entry := (.mul (.atom entry416) (.pow expr7851 2))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows12

/- Erdos1020General/CodeRows13.lean -/
section FileCodeRows13
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr9313 : Term Entry := (.mul (.pow expr7851 2) (.atom entry416))
def traceBlocks2400 : List (Term Entry) := [
  (.div (.add expr9210 expr9210) (.nat 2)), (.div (.add (.add (.sub expr9213 expr9215) (.mul (.arg (.name .lo)) expr9219)) (.add (.sub expr9213 expr9223) (.mul (.arg (.name .lo)) expr9227))) (.nat 2)),
  (.div (.add expr9239 expr9239) (.nat 2)), expr341,
  expr346, expr350,
  (.div (.add expr9243 expr9243) (.nat 2)), (.div (.add expr9247 expr9247) (.nat 2)),
  (.div (.add expr9251 expr9251) (.nat 2)), (.div (.add expr9255 expr9255) (.nat 2)),
  (.div (.add expr9259 expr9259) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr9219) (.sub expr9213 expr9215)) (.sub (.mul (.arg (.name .hi)) expr9227) (.sub expr9213 expr9223))) (.nat 2)),
  (.div (.add expr9269 expr9269) (.nat 2)), (.div (.add expr9272 expr9272) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry368)) (.mul (.mul .one expr7851) (.atom entry368))) (.nat 2)), (.div (.add expr9282 expr9282) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry368)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9291 (.atom entry368)) (.mul expr9293 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9297 (.atom entry368)) (.mul expr9297 (.atom entry368))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry368)) (.mul (.mul .one (.atom entry416)) (.atom entry368))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry368)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9311 (.atom entry368)) (.mul expr9313 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry368)) (.mul expr1899 (.atom entry368))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry368)) (.mul (.mul .one (.atom entry1358)) (.atom entry368))) (.nat 2))]
def expr9324 : Term Entry := (.mul (.atom entry1358) expr7851)
def expr9326 : Term Entry := (.mul expr7851 (.atom entry1358))
def expr9330 : Term Entry := (.mul (.atom entry1358) (.pow expr7851 2))
def expr9332 : Term Entry := (.mul (.pow expr7851 2) (.atom entry1358))
def expr9349 : Term Entry := (.mul (.atom entry1353) expr7851)
def expr9351 : Term Entry := (.mul expr7851 (.atom entry1353))
def expr9355 : Term Entry := (.mul (.atom entry1353) (.pow expr7851 2))
def expr9357 : Term Entry := (.mul (.pow expr7851 2) (.atom entry1353))
def expr9361 : Term Entry := (.mul (.atom entry1353) (.atom entry416))
def expr9363 : Term Entry := (.mul (.atom entry416) (.atom entry1353))
def expr9367 : Term Entry := (.mul (.atom entry1353) (.atom entry1358))
def expr9369 : Term Entry := (.mul (.atom entry1358) (.atom entry1353))
def expr9373 : Term Entry := (.mul (.atom entry1353) (.atom entry1353))
def expr9383 : Term Entry := (.mul (.atom entry1360) expr7851)
def expr9385 : Term Entry := (.mul expr7851 (.atom entry1360))
def expr9389 : Term Entry := (.mul (.atom entry1360) (.pow expr7851 2))
def expr9391 : Term Entry := (.mul (.pow expr7851 2) (.atom entry1360))
def expr9395 : Term Entry := (.mul (.atom entry1360) (.atom entry416))
def expr9397 : Term Entry := (.mul (.atom entry416) (.atom entry1360))
def expr9401 : Term Entry := (.mul (.atom entry1360) (.atom entry1358))
def expr9403 : Term Entry := (.mul (.atom entry1358) (.atom entry1360))
def expr9407 : Term Entry := (.mul (.atom entry1360) (.atom entry1353))
def expr9409 : Term Entry := (.mul (.atom entry1353) (.atom entry1360))
def expr9413 : Term Entry := (.mul (.atom entry1360) (.atom entry1360))
def expr9423 : Term Entry := (.mul (.atom entry1361) expr7851)
def expr9425 : Term Entry := (.mul expr7851 (.atom entry1361))
def expr9429 : Term Entry := (.mul (.atom entry1361) (.pow expr7851 2))
def expr9431 : Term Entry := (.mul (.pow expr7851 2) (.atom entry1361))
def expr9435 : Term Entry := (.mul (.atom entry1361) (.atom entry416))
def expr9437 : Term Entry := (.mul (.atom entry416) (.atom entry1361))
def expr9441 : Term Entry := (.mul (.atom entry1361) (.atom entry1358))
def expr9443 : Term Entry := (.mul (.atom entry1358) (.atom entry1361))
def expr9447 : Term Entry := (.mul (.atom entry1361) (.atom entry1353))
def expr9449 : Term Entry := (.mul (.atom entry1353) (.atom entry1361))
def expr9453 : Term Entry := (.mul (.atom entry1361) (.atom entry1360))
def expr9455 : Term Entry := (.mul (.atom entry1360) (.atom entry1361))
def traceBlocks2424 : List (Term Entry) := [
  (.div (.add (.mul expr9324 (.atom entry368)) (.mul expr9326 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9330 (.atom entry368)) (.mul expr9332 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry368)) (.mul expr1943 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry368)) (.mul expr1947 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry368)) (.mul (.mul .one (.atom entry1353)) (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9349 (.atom entry368)) (.mul expr9351 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9355 (.atom entry368)) (.mul expr9357 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9361 (.atom entry368)) (.mul expr9363 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9367 (.atom entry368)) (.mul expr9369 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9373 (.atom entry368)) (.mul expr9373 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry368)) (.mul (.mul .one (.atom entry1360)) (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry368)) (.mul expr9385 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9389 (.atom entry368)) (.mul expr9391 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry368)) (.mul expr9397 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry368)) (.mul expr9403 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9407 (.atom entry368)) (.mul expr9409 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry368)) (.mul expr9413 (.atom entry368))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry368)) (.mul (.mul .one (.atom entry1361)) (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry368)) (.mul expr9425 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9429 (.atom entry368)) (.mul expr9431 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry368)) (.mul expr9437 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry368)) (.mul expr9443 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9447 (.atom entry368)) (.mul expr9449 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry368)) (.mul expr9455 (.atom entry368))) (.nat 2))]
def expr9459 : Term Entry := (.mul (.atom entry1361) (.atom entry1361))
def expr9464 : Term Entry := (.mul (.mul .one .one) (.atom entry363))
def expr9467 : Term Entry := (.mul (.mul .one expr7851) (.atom entry363))
def expr9468 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry363))
def expr9496 : Term Entry := (.mul (.mul .one .one) (.atom entry361))
def expr9498 : Term Entry := (.div (.add expr9496 expr9496) (.nat 2))
def expr9501 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry363))
def expr9528 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry361))
def expr9529 : Term Entry := (.mul (.mul .one expr7851) (.atom entry361))
def expr9532 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry361))
def expr9536 : Term Entry := (.mul (.mul .one .one) (.atom entry367))
def traceBlocks2448 : List (Term Entry) := [
  (.div (.add (.mul expr9459 (.atom entry368)) (.mul expr9459 (.atom entry368))) (.nat 2)), (.div (.add expr9464 expr9464) (.nat 2)),
  (.div (.add expr9467 expr9468) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry363)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry363))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry363)) (.mul (.mul (.atom entry416) .one) (.atom entry363))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry363)) (.mul (.mul (.atom entry1358) .one) (.atom entry363))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry363)) (.mul (.mul (.atom entry1353) .one) (.atom entry363))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry363)) (.mul (.mul (.atom entry1360) .one) (.atom entry363))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry363)) (.mul (.mul (.atom entry1361) .one) (.atom entry363))) (.nat 2)), expr9498,
  (.div (.add expr9468 expr9467) (.nat 2)), (.div (.add expr9501 expr9501) (.nat 2)),
  (.div (.add (.mul expr9293 (.atom entry363)) (.mul expr9291 (.atom entry363))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry363)) (.mul (.mul (.atom entry416) expr7851) (.atom entry363))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry363)) (.mul expr9324 (.atom entry363))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry363)) (.mul expr9349 (.atom entry363))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry363)) (.mul expr9383 (.atom entry363))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry363)) (.mul expr9423 (.atom entry363))) (.nat 2)),
  (.div (.add expr9528 expr9529) (.nat 2)), (.div (.add expr9532 expr9532) (.nat 2)),
  (.div (.add expr9536 expr9536) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry367)) (.mul (.mul expr7851 .one) (.atom entry367))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry367)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry367))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry367)) (.mul (.mul (.atom entry416) .one) (.atom entry367))) (.nat 2))]
def expr9578 : Term Entry := (.mul (.mul .one .one) (.atom entry366))
def expr9608 : Term Entry := (.mul (.mul .one .one) (.atom entry359))
def expr9622 : Term Entry := (.mul (.mul .one .one) (.atom entry358))
def expr9625 : Term Entry := (.mul (.mul .one .one) (.atom entry357))
def expr9627 : Term Entry := (.div (.add expr9625 expr9625) (.nat 2))
def expr9628 : Term Entry := (.mul (.mul .one expr7851) (.atom entry357))
def expr9629 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry357))
def expr9636 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry357))
def expr9637 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry357))
def expr9640 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry357))
def expr9641 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry357))
def traceBlocks2472 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry367)) (.mul (.mul (.atom entry1358) .one) (.atom entry367))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry367)) (.mul (.mul (.atom entry1353) .one) (.atom entry367))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry367)) (.mul (.mul (.atom entry1360) .one) (.atom entry367))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry367)) (.mul (.mul (.atom entry1361) .one) (.atom entry367))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry365)) (.mul (.mul .one .one) (.atom entry362))) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry365)) (.mul (.mul expr7851 .one) (.atom entry362))) (.nat 2)),
  (.div (.add expr9578 expr9578) (.nat 2)), expr9498,
  (.div (.add expr9529 expr9528) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry361)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry361))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry361)) (.mul (.mul (.atom entry416) .one) (.atom entry361))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry361)) (.mul (.mul (.atom entry1358) .one) (.atom entry361))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry361)) (.mul (.mul (.atom entry1353) .one) (.atom entry361))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry361)) (.mul (.mul (.atom entry1360) .one) (.atom entry361))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry361)) (.mul (.mul (.atom entry1361) .one) (.atom entry361))) (.nat 2)), (.div (.add expr9608 expr9608) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry359)) (.mul (.mul expr7851 .one) (.atom entry359))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry360)) (.mul (.mul .one .one) (.atom entry364))) (.nat 2)),
  (.div (.add expr9622 expr9622) (.nat 2)), expr9627,
  (.div (.add expr9628 expr9629) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry357)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry357))) (.nat 2)),
  (.div (.add expr9636 expr9637) (.nat 2)), (.div (.add expr9640 expr9641) (.nat 2))]
def expr9648 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry357))
def expr9649 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry357))
def expr9652 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry357))
def expr9653 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry357))
def expr9657 : Term Entry := (.mul (.mul .one .one) (.atom entry355))
def expr9659 : Term Entry := (.div (.add expr9657 expr9657) (.nat 2))
def expr9663 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry355)) (.mul (.mul expr7851 .one) (.atom entry355))) (.nat 2))
def expr9665 : Term Entry := (.mul (.mul .one .one) (.atom entry356))
def expr9669 : Term Entry := (.mul (.mul .one .one) (.atom entry354))
def expr9671 : Term Entry := (.div (.add expr9669 expr9669) (.nat 2))
def expr9673 : Term Entry := (.mul (.mul .one .one) (.atom entry372))
def expr9677 : Term Entry := (.mul (.mul .one .one) (.atom entry353))
def expr9709 : Term Entry := (.mul (.mul .one .one) (.atom entry351))
def expr9717 : Term Entry := (.mul (.mul .one .one) (.atom entry352))
def expr9721 : Term Entry := (.mul (.mul .one .one) (.atom entry350))
def expr9731 : Term Entry := (.mul (.mul .one .one) (.atom entry369))
def traceBlocks2496 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry357)) (.mul (.mul (.atom entry1353) .one) (.atom entry357))) (.nat 2)), (.div (.add expr9648 expr9649) (.nat 2)),
  (.div (.add expr9652 expr9653) (.nat 2)), expr9659,
  expr9663, (.div (.add expr9665 expr9665) (.nat 2)),
  expr9671, (.div (.add expr9673 expr9673) (.nat 2)),
  (.div (.add expr9677 expr9677) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry353)) (.mul (.mul expr7851 .one) (.atom entry353))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry353)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry353))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry353)) (.mul (.mul (.atom entry416) .one) (.atom entry353))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry353)) (.mul (.mul (.atom entry1358) .one) (.atom entry353))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry353)) (.mul (.mul (.atom entry1353) .one) (.atom entry353))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry353)) (.mul (.mul (.atom entry1360) .one) (.atom entry353))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry353)) (.mul (.mul (.atom entry1361) .one) (.atom entry353))) (.nat 2)),
  (.div (.add expr9709 expr9709) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry351)) (.mul (.mul expr7851 .one) (.atom entry351))) (.nat 2)),
  (.div (.add expr9717 expr9717) (.nat 2)), (.div (.add expr9721 expr9721) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry370)) (.mul (.mul .one .one) (.atom entry371))) (.nat 2)), (.div (.add expr9731 expr9731) (.nat 2)),
  expr9627, (.div (.add expr9629 expr9628) (.nat 2))]
def expr9736 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry357))
def traceBlocks2520 : List (Term Entry) := [
  (.div (.add expr9736 expr9736) (.nat 2)), (.div (.add expr9637 expr9636) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry357)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry357))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry357)) (.mul expr1899 (.atom entry357))) (.nat 2)),
  (.div (.add expr9641 expr9640) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry357)) (.mul expr9326 (.atom entry357))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry357)) (.mul expr1943 (.atom entry357))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry357)) (.mul expr1947 (.atom entry357))) (.nat 2)),
  (.div (.add expr9649 expr9648) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry357)) (.mul expr9385 (.atom entry357))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry357)) (.mul expr9397 (.atom entry357))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry357)) (.mul expr9403 (.atom entry357))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry357)) (.mul expr9413 (.atom entry357))) (.nat 2)), (.div (.add expr9653 expr9652) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry357)) (.mul expr9425 (.atom entry357))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry357)) (.mul expr9437 (.atom entry357))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry357)) (.mul expr9443 (.atom entry357))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry357)) (.mul expr9455 (.atom entry357))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry357)) (.mul expr9459 (.atom entry357))) (.nat 2)), expr9659,
  expr9663, (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry355)) (.mul (.mul (.atom entry416) .one) (.atom entry355))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry355)) (.mul (.mul (.atom entry1358) .one) (.atom entry355))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry355)) (.mul (.mul (.atom entry1360) .one) (.atom entry355))) (.nat 2))]
def expr9815 : Term Entry := (.mul (.mul .one .one) (.atom entry391))
def expr9822 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry391))
def traceBlocks2544 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry355)) (.mul (.mul (.atom entry1361) .one) (.atom entry355))) (.nat 2)), expr9671,
  (.div (.add expr9815 expr9815) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry391)) (.mul (.mul .one expr7851) (.atom entry391))) (.nat 2)),
  (.div (.add expr9822 expr9822) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry391)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9291 (.atom entry391)) (.mul expr9293 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9297 (.atom entry391)) (.mul expr9297 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry391)) (.mul (.mul .one (.atom entry416)) (.atom entry391))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry391)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9311 (.atom entry391)) (.mul expr9313 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry391)) (.mul expr1899 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry391)) (.mul (.mul .one (.atom entry1358)) (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry391)) (.mul expr9326 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9330 (.atom entry391)) (.mul expr9332 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry391)) (.mul expr1943 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry391)) (.mul expr1947 (.atom entry391))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry391)) (.mul (.mul .one (.atom entry1353)) (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9349 (.atom entry391)) (.mul expr9351 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9355 (.atom entry391)) (.mul expr9357 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9361 (.atom entry391)) (.mul expr9363 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9367 (.atom entry391)) (.mul expr9369 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9373 (.atom entry391)) (.mul expr9373 (.atom entry391))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry391)) (.mul (.mul .one (.atom entry1360)) (.atom entry391))) (.nat 2))]
def expr9952 : Term Entry := (.mul (.mul .one .one) (.atom entry386))
def expr9955 : Term Entry := (.mul (.mul .one expr7851) (.atom entry386))
def expr9956 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry386))
def expr9984 : Term Entry := (.mul (.mul .one .one) (.atom entry384))
def expr9986 : Term Entry := (.div (.add expr9984 expr9984) (.nat 2))
def traceBlocks2568 : List (Term Entry) := [
  (.div (.add (.mul expr9383 (.atom entry391)) (.mul expr9385 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9389 (.atom entry391)) (.mul expr9391 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry391)) (.mul expr9397 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry391)) (.mul expr9403 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9407 (.atom entry391)) (.mul expr9409 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry391)) (.mul expr9413 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry391)) (.mul (.mul .one (.atom entry1361)) (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry391)) (.mul expr9425 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9429 (.atom entry391)) (.mul expr9431 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry391)) (.mul expr9437 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry391)) (.mul expr9443 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9447 (.atom entry391)) (.mul expr9449 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry391)) (.mul expr9455 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry391)) (.mul expr9459 (.atom entry391))) (.nat 2)),
  (.div (.add expr9952 expr9952) (.nat 2)), (.div (.add expr9955 expr9956) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry386)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry386))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry386)) (.mul (.mul (.atom entry416) .one) (.atom entry386))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry386)) (.mul (.mul (.atom entry1358) .one) (.atom entry386))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry386)) (.mul (.mul (.atom entry1353) .one) (.atom entry386))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry386)) (.mul (.mul (.atom entry1360) .one) (.atom entry386))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry386)) (.mul (.mul (.atom entry1361) .one) (.atom entry386))) (.nat 2)),
  expr9986, (.div (.add expr9956 expr9955) (.nat 2))]
def expr9989 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry386))
def expr10016 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry384))
def expr10017 : Term Entry := (.mul (.mul .one expr7851) (.atom entry384))
def expr10020 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry384))
def expr10024 : Term Entry := (.mul (.mul .one .one) (.atom entry390))
def expr10066 : Term Entry := (.mul (.mul .one .one) (.atom entry389))
def traceBlocks2592 : List (Term Entry) := [
  (.div (.add expr9989 expr9989) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry386)) (.mul expr9291 (.atom entry386))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry386)) (.mul (.mul (.atom entry416) expr7851) (.atom entry386))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry386)) (.mul expr9324 (.atom entry386))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry386)) (.mul expr9349 (.atom entry386))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry386)) (.mul expr9383 (.atom entry386))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry386)) (.mul expr9423 (.atom entry386))) (.nat 2)), (.div (.add expr10016 expr10017) (.nat 2)),
  (.div (.add expr10020 expr10020) (.nat 2)), (.div (.add expr10024 expr10024) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry390)) (.mul (.mul expr7851 .one) (.atom entry390))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry390)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry390))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry390)) (.mul (.mul (.atom entry416) .one) (.atom entry390))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry390)) (.mul (.mul (.atom entry1358) .one) (.atom entry390))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry390)) (.mul (.mul (.atom entry1353) .one) (.atom entry390))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry390)) (.mul (.mul (.atom entry1360) .one) (.atom entry390))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry390)) (.mul (.mul (.atom entry1361) .one) (.atom entry390))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry388)) (.mul (.mul .one .one) (.atom entry385))) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry388)) (.mul (.mul expr7851 .one) (.atom entry385))) (.nat 2)), (.div (.add expr10066 expr10066) (.nat 2)),
  expr9986, (.div (.add expr10017 expr10016) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry384)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry384))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry384)) (.mul (.mul (.atom entry416) .one) (.atom entry384))) (.nat 2))]
def expr10096 : Term Entry := (.mul (.mul .one .one) (.atom entry382))
def expr10110 : Term Entry := (.mul (.mul .one .one) (.atom entry381))
def expr10113 : Term Entry := (.mul (.mul .one .one) (.atom entry380))
def expr10115 : Term Entry := (.div (.add expr10113 expr10113) (.nat 2))
def expr10116 : Term Entry := (.mul (.mul .one expr7851) (.atom entry380))
def expr10117 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry380))
def expr10124 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry380))
def expr10125 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry380))
def expr10128 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry380))
def expr10129 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry380))
def expr10136 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry380))
def expr10137 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry380))
def expr10140 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry380))
def expr10141 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry380))
def expr10145 : Term Entry := (.mul (.mul .one .one) (.atom entry378))
def expr10147 : Term Entry := (.div (.add expr10145 expr10145) (.nat 2))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows13

/- Erdos1020General/CodeRows14.lean -/
section FileCodeRows14
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr10151 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry378)) (.mul (.mul expr7851 .one) (.atom entry378))) (.nat 2))
def expr10153 : Term Entry := (.mul (.mul .one .one) (.atom entry379))
def expr10157 : Term Entry := (.mul (.mul .one .one) (.atom entry377))
def expr10159 : Term Entry := (.div (.add expr10157 expr10157) (.nat 2))
def expr10161 : Term Entry := (.mul (.mul .one .one) (.atom entry395))
def expr10165 : Term Entry := (.mul (.mul .one .one) (.atom entry376))
def traceBlocks2616 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry384)) (.mul (.mul (.atom entry1358) .one) (.atom entry384))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry384)) (.mul (.mul (.atom entry1353) .one) (.atom entry384))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry384)) (.mul (.mul (.atom entry1360) .one) (.atom entry384))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry384)) (.mul (.mul (.atom entry1361) .one) (.atom entry384))) (.nat 2)),
  (.div (.add expr10096 expr10096) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry382)) (.mul (.mul expr7851 .one) (.atom entry382))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry383)) (.mul (.mul .one .one) (.atom entry387))) (.nat 2)), (.div (.add expr10110 expr10110) (.nat 2)),
  expr10115, (.div (.add expr10116 expr10117) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry380)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry380))) (.nat 2)), (.div (.add expr10124 expr10125) (.nat 2)),
  (.div (.add expr10128 expr10129) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry380)) (.mul (.mul (.atom entry1353) .one) (.atom entry380))) (.nat 2)),
  (.div (.add expr10136 expr10137) (.nat 2)), (.div (.add expr10140 expr10141) (.nat 2)),
  expr10147, expr10151,
  (.div (.add expr10153 expr10153) (.nat 2)), expr10159,
  (.div (.add expr10161 expr10161) (.nat 2)), (.div (.add expr10165 expr10165) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry376)) (.mul (.mul expr7851 .one) (.atom entry376))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry376)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry376))) (.nat 2))]
def expr10197 : Term Entry := (.mul (.mul .one .one) (.atom entry374))
def expr10205 : Term Entry := (.mul (.mul .one .one) (.atom entry375))
def expr10209 : Term Entry := (.mul (.mul .one .one) (.atom entry373))
def expr10219 : Term Entry := (.mul (.mul .one .one) (.atom entry392))
def expr10223 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry406))
def expr10224 : Term Entry := (.mul (.mul .one expr7851) (.atom entry406))
def expr10227 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry406))
def expr10255 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry403))
def expr10256 : Term Entry := (.mul (.mul .one expr7851) (.atom entry403))
def expr10259 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry403))
def expr10268 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry401))
def expr10269 : Term Entry := (.mul (.mul .one expr7851) (.atom entry401))
def expr10273 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry399))
def expr10274 : Term Entry := (.mul (.mul .one expr7851) (.atom entry399))
def traceBlocks2640 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry376)) (.mul (.mul (.atom entry416) .one) (.atom entry376))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry376)) (.mul (.mul (.atom entry1358) .one) (.atom entry376))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry376)) (.mul (.mul (.atom entry1353) .one) (.atom entry376))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry376)) (.mul (.mul (.atom entry1360) .one) (.atom entry376))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry376)) (.mul (.mul (.atom entry1361) .one) (.atom entry376))) (.nat 2)), (.div (.add expr10197 expr10197) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry374)) (.mul (.mul expr7851 .one) (.atom entry374))) (.nat 2)), (.div (.add expr10205 expr10205) (.nat 2)),
  (.div (.add expr10209 expr10209) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry393)) (.mul (.mul .one .one) (.atom entry394))) (.nat 2)),
  (.div (.add expr10219 expr10219) (.nat 2)), (.div (.add expr10223 expr10224) (.nat 2)),
  (.div (.add expr10227 expr10227) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry406)) (.mul expr9291 (.atom entry406))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry406)) (.mul (.mul (.atom entry416) expr7851) (.atom entry406))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry406)) (.mul expr9324 (.atom entry406))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry406)) (.mul expr9349 (.atom entry406))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry406)) (.mul expr9383 (.atom entry406))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry406)) (.mul expr9423 (.atom entry406))) (.nat 2)), (.div (.add expr10255 expr10256) (.nat 2)),
  (.div (.add expr10259 expr10259) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry405)) (.mul (.mul .one expr7851) (.atom entry405))) (.nat 2)),
  (.div (.add expr10268 expr10269) (.nat 2)), (.div (.add expr10273 expr10274) (.nat 2))]
def expr10283 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry412))
def expr10286 : Term Entry := (.mul (.mul .one .one) (.atom entry406))
def expr10315 : Term Entry := (.mul (.mul .one .one) (.atom entry403))
def expr10317 : Term Entry := (.div (.add expr10315 expr10315) (.nat 2))
def expr10319 : Term Entry := (.div (.add expr10256 expr10255) (.nat 2))
def expr10320 : Term Entry := (.mul (.mul .one .one) (.atom entry405))
def expr10323 : Term Entry := (.mul (.mul .one .one) (.atom entry401))
def expr10325 : Term Entry := (.div (.add expr10323 expr10323) (.nat 2))
def expr10326 : Term Entry := (.mul (.mul .one .one) (.atom entry399))
def expr10328 : Term Entry := (.div (.add expr10326 expr10326) (.nat 2))
def expr10329 : Term Entry := (.mul (.mul .one .one) (.atom entry397))
def expr10335 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry412)) (.mul (.mul expr7851 .one) (.atom entry412))) (.nat 2))
def expr10336 : Term Entry := (.mul (.mul .one .one) (.atom entry412))
def expr10338 : Term Entry := (.div (.add expr10336 expr10336) (.nat 2))
def traceBlocks2664 : List (Term Entry) := [
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry397)) (.mul (.mul .one expr7851) (.atom entry397))) (.nat 2)), (.div (.add expr10283 expr10283) (.nat 2)),
  (.div (.add expr10286 expr10286) (.nat 2)), (.div (.add expr10224 expr10223) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry406)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry406))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry406)) (.mul (.mul (.atom entry416) .one) (.atom entry406))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry406)) (.mul (.mul (.atom entry1358) .one) (.atom entry406))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry406)) (.mul (.mul (.atom entry1353) .one) (.atom entry406))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry406)) (.mul (.mul (.atom entry1360) .one) (.atom entry406))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry406)) (.mul (.mul (.atom entry1361) .one) (.atom entry406))) (.nat 2)),
  expr10317, expr10319,
  (.div (.add expr10320 expr10320) (.nat 2)), expr10325,
  expr10328, (.div (.add expr10329 expr10329) (.nat 2)),
  expr10335, expr10338,
  expr10338, expr10335,
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry412)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry412))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry412)) (.mul (.mul (.atom entry416) .one) (.atom entry412))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry412)) (.mul (.mul (.atom entry1358) .one) (.atom entry412))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry412)) (.mul (.mul (.atom entry1353) .one) (.atom entry412))) (.nat 2))]
def expr10364 : Term Entry := (.mul (.mul .one .one) (.atom entry410))
def expr10366 : Term Entry := (.div (.add expr10364 expr10364) (.nat 2))
def expr10370 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry410)) (.mul (.mul expr7851 .one) (.atom entry410))) (.nat 2))
def expr10372 : Term Entry := (.mul (.mul .one .one) (.atom entry411))
def expr10376 : Term Entry := (.mul (.mul .one .one) (.atom entry409))
def expr10378 : Term Entry := (.div (.add expr10376 expr10376) (.nat 2))
def expr10380 : Term Entry := (.mul (.mul .one .one) (.atom entry408))
def expr10382 : Term Entry := (.div (.add expr10380 expr10380) (.nat 2))
def expr10384 : Term Entry := (.mul (.mul .one .one) (.atom entry407))
def expr10392 : Term Entry := (.mul (.mul .one .one) (.atom entry414))
def expr10396 : Term Entry := (.mul (.mul .one .one) (.atom entry415))
def expr10432 : Term Entry := (.mul (.mul .one .one) (.atom entry400))
def expr10436 : Term Entry := (.mul (.mul .one .one) (.atom entry398))
def expr10438 : Term Entry := (.div (.add expr10436 expr10436) (.nat 2))
def traceBlocks2688 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry412)) (.mul (.mul (.atom entry1360) .one) (.atom entry412))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry412)) (.mul (.mul (.atom entry1361) .one) (.atom entry412))) (.nat 2)),
  expr10366, expr10370,
  (.div (.add expr10372 expr10372) (.nat 2)), expr10378,
  expr10382, (.div (.add expr10384 expr10384) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry414)) (.mul (.mul expr7851 .one) (.atom entry414))) (.nat 2)), (.div (.add expr10392 expr10392) (.nat 2)),
  (.div (.add expr10396 expr10396) (.nat 2)), expr10317,
  expr10319, (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry403)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry403))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry403)) (.mul (.mul (.atom entry416) .one) (.atom entry403))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry403)) (.mul (.mul (.atom entry1358) .one) (.atom entry403))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry403)) (.mul (.mul (.atom entry1353) .one) (.atom entry403))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry403)) (.mul (.mul (.atom entry1360) .one) (.atom entry403))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry403)) (.mul (.mul (.atom entry1361) .one) (.atom entry403))) (.nat 2)), expr10325,
  (.div (.add expr10269 expr10268) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry402)) (.mul (.mul .one .one) (.atom entry404))) (.nat 2)),
  (.div (.add expr10432 expr10432) (.nat 2)), expr10438]
def expr10440 : Term Entry := (.mul (.mul .one .one) (.atom entry396))
def expr10444 : Term Entry := (.mul (.mul .one .one) (.atom entry413))
def expr10449 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry380))
def traceBlocks2712 : List (Term Entry) := [
  (.div (.add expr10440 expr10440) (.nat 2)), expr10370,
  expr10366, (.div (.add expr10444 expr10444) (.nat 2)),
  expr10378, expr10115,
  (.div (.add expr10117 expr10116) (.nat 2)), (.div (.add expr10449 expr10449) (.nat 2)),
  (.div (.add expr10125 expr10124) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry380)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry380))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry380)) (.mul expr1899 (.atom entry380))) (.nat 2)), (.div (.add expr10129 expr10128) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry380)) (.mul expr9326 (.atom entry380))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry380)) (.mul expr1943 (.atom entry380))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry380)) (.mul expr1947 (.atom entry380))) (.nat 2)), (.div (.add expr10137 expr10136) (.nat 2)),
  (.div (.add (.mul expr9383 (.atom entry380)) (.mul expr9385 (.atom entry380))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry380)) (.mul expr9397 (.atom entry380))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry380)) (.mul expr9403 (.atom entry380))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry380)) (.mul expr9413 (.atom entry380))) (.nat 2)),
  (.div (.add expr10141 expr10140) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry380)) (.mul expr9425 (.atom entry380))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry380)) (.mul expr9437 (.atom entry380))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry380)) (.mul expr9443 (.atom entry380))) (.nat 2))]
def expr10549 : Term Entry := (.sub (.sub (.atom entry1286) (.mul (.arg (.name .D)) (.atom entry368))) (.mul (.arg (.name .E)) (.atom entry391)))
def expr10550 : Term Entry := (.mul (.mul .one .one) expr10549)
def expr10557 : Term Entry := (.mul (.mul expr7851 expr7851) expr10549)
def traceBlocks2736 : List (Term Entry) := [
  (.div (.add (.mul expr9453 (.atom entry380)) (.mul expr9455 (.atom entry380))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry380)) (.mul expr9459 (.atom entry380))) (.nat 2)),
  expr10147, expr10151,
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry378)) (.mul (.mul (.atom entry416) .one) (.atom entry378))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry378)) (.mul (.mul (.atom entry1358) .one) (.atom entry378))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry378)) (.mul (.mul (.atom entry1360) .one) (.atom entry378))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry378)) (.mul (.mul (.atom entry1361) .one) (.atom entry378))) (.nat 2)),
  expr10159, expr10328,
  (.div (.add expr10274 expr10273) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry399)) (.mul (.mul (.atom entry416) .one) (.atom entry399))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry399)) (.mul (.mul (.atom entry1358) .one) (.atom entry399))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry399)) (.mul (.mul (.atom entry1360) .one) (.atom entry399))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry399)) (.mul (.mul (.atom entry1361) .one) (.atom entry399))) (.nat 2)), expr10438,
  expr10382, (.div (.add expr10550 expr10550) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) expr10549) (.mul (.mul .one expr7851) expr10549)) (.nat 2)), (.div (.add expr10557 expr10557) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) expr10549) (.mul (.mul .one (.pow expr7851 2)) expr10549)) (.nat 2)), (.div (.add (.mul expr9291 expr10549) (.mul expr9293 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9297 expr10549) (.mul expr9297 expr10549)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) expr10549) (.mul (.mul .one (.atom entry416)) expr10549)) (.nat 2))]
def traceBlocks2760 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry416) expr7851) expr10549) (.mul (.mul expr7851 (.atom entry416)) expr10549)) (.nat 2)), (.div (.add (.mul expr9311 expr10549) (.mul expr9313 expr10549)) (.nat 2)),
  (.div (.add (.mul expr1899 expr10549) (.mul expr1899 expr10549)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) expr10549) (.mul (.mul .one (.atom entry1358)) expr10549)) (.nat 2)),
  (.div (.add (.mul expr9324 expr10549) (.mul expr9326 expr10549)) (.nat 2)), (.div (.add (.mul expr9330 expr10549) (.mul expr9332 expr10549)) (.nat 2)),
  (.div (.add (.mul expr1941 expr10549) (.mul expr1943 expr10549)) (.nat 2)), (.div (.add (.mul expr1947 expr10549) (.mul expr1947 expr10549)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) expr10549) (.mul (.mul .one (.atom entry1353)) expr10549)) (.nat 2)), (.div (.add (.mul expr9349 expr10549) (.mul expr9351 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9355 expr10549) (.mul expr9357 expr10549)) (.nat 2)), (.div (.add (.mul expr9361 expr10549) (.mul expr9363 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9367 expr10549) (.mul expr9369 expr10549)) (.nat 2)), (.div (.add (.mul expr9373 expr10549) (.mul expr9373 expr10549)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) expr10549) (.mul (.mul .one (.atom entry1360)) expr10549)) (.nat 2)), (.div (.add (.mul expr9383 expr10549) (.mul expr9385 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9389 expr10549) (.mul expr9391 expr10549)) (.nat 2)), (.div (.add (.mul expr9395 expr10549) (.mul expr9397 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9401 expr10549) (.mul expr9403 expr10549)) (.nat 2)), (.div (.add (.mul expr9407 expr10549) (.mul expr9409 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9413 expr10549) (.mul expr9413 expr10549)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) expr10549) (.mul (.mul .one (.atom entry1361)) expr10549)) (.nat 2)),
  (.div (.add (.mul expr9423 expr10549) (.mul expr9425 expr10549)) (.nat 2)), (.div (.add (.mul expr9429 expr10549) (.mul expr9431 expr10549)) (.nat 2))]
def expr10689 : Term Entry := (.sub (.sub (.atom entry1239) (.mul (.arg (.name .D)) (.atom entry363))) (.mul (.arg (.name .E)) (.atom entry386)))
def expr10690 : Term Entry := (.mul (.mul .one .one) expr10689)
def expr10693 : Term Entry := (.mul (.mul .one expr7851) expr10689)
def expr10694 : Term Entry := (.mul (.mul expr7851 .one) expr10689)
def expr10724 : Term Entry := (.sub (.sub (.atom entry1213) (.mul (.arg (.name .D)) (.atom entry361))) (.mul (.arg (.name .E)) (.atom entry384)))
def expr10725 : Term Entry := (.mul (.mul .one .one) expr10724)
def expr10727 : Term Entry := (.div (.add expr10725 expr10725) (.nat 2))
def expr10730 : Term Entry := (.mul (.mul expr7851 expr7851) expr10689)
def expr10757 : Term Entry := (.mul (.mul expr7851 .one) expr10724)
def expr10758 : Term Entry := (.mul (.mul .one expr7851) expr10724)
def expr10761 : Term Entry := (.mul (.mul expr7851 expr7851) expr10724)
def traceBlocks2784 : List (Term Entry) := [
  (.div (.add (.mul expr9435 expr10549) (.mul expr9437 expr10549)) (.nat 2)), (.div (.add (.mul expr9441 expr10549) (.mul expr9443 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9447 expr10549) (.mul expr9449 expr10549)) (.nat 2)), (.div (.add (.mul expr9453 expr10549) (.mul expr9455 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9459 expr10549) (.mul expr9459 expr10549)) (.nat 2)), (.div (.add expr10690 expr10690) (.nat 2)),
  (.div (.add expr10693 expr10694) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr10689) (.mul (.mul (.pow expr7851 2) .one) expr10689)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr10689) (.mul (.mul (.atom entry416) .one) expr10689)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr10689) (.mul (.mul (.atom entry1358) .one) expr10689)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr10689) (.mul (.mul (.atom entry1353) .one) expr10689)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr10689) (.mul (.mul (.atom entry1360) .one) expr10689)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr10689) (.mul (.mul (.atom entry1361) .one) expr10689)) (.nat 2)), expr10727,
  (.div (.add expr10694 expr10693) (.nat 2)), (.div (.add expr10730 expr10730) (.nat 2)),
  (.div (.add (.mul expr9293 expr10689) (.mul expr9291 expr10689)) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr10689) (.mul (.mul (.atom entry416) expr7851) expr10689)) (.nat 2)),
  (.div (.add (.mul expr9326 expr10689) (.mul expr9324 expr10689)) (.nat 2)), (.div (.add (.mul expr9351 expr10689) (.mul expr9349 expr10689)) (.nat 2)),
  (.div (.add (.mul expr9385 expr10689) (.mul expr9383 expr10689)) (.nat 2)), (.div (.add (.mul expr9425 expr10689) (.mul expr9423 expr10689)) (.nat 2)),
  (.div (.add expr10757 expr10758) (.nat 2)), (.div (.add expr10761 expr10761) (.nat 2))]
def expr10767 : Term Entry := (.sub (.sub (.atom entry1261) (.mul (.arg (.name .D)) (.atom entry367))) (.mul (.arg (.name .E)) (.atom entry390)))
def expr10768 : Term Entry := (.mul (.mul .one .one) expr10767)
def expr10802 : Term Entry := (.sub (.sub (.atom entry1246) (.mul (.arg (.name .D)) (.atom entry365))) (.mul (.arg (.name .E)) (.atom entry388)))
def expr10807 : Term Entry := (.sub (.sub (.atom entry1225) (.mul (.arg (.name .D)) (.atom entry362))) (.mul (.arg (.name .E)) (.atom entry385)))
def expr10819 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1258) (.mul (.arg (.name .D)) (.atom entry366))) (.mul (.arg (.name .E)) (.atom entry389))))
def expr10851 : Term Entry := (.sub (.sub (.atom entry1198) (.mul (.arg (.name .D)) (.atom entry359))) (.mul (.arg (.name .E)) (.atom entry382)))
def expr10852 : Term Entry := (.mul (.mul .one .one) expr10851)
def expr10875 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1193) (.mul (.arg (.name .D)) (.atom entry358))) (.mul (.arg (.name .E)) (.atom entry381))))
def traceBlocks2808 : List (Term Entry) := [
  (.div (.add expr10768 expr10768) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr10767) (.mul (.mul expr7851 .one) expr10767)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr10767) (.mul (.mul (.pow expr7851 2) .one) expr10767)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr10767) (.mul (.mul (.atom entry416) .one) expr10767)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr10767) (.mul (.mul (.atom entry1358) .one) expr10767)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr10767) (.mul (.mul (.atom entry1353) .one) expr10767)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr10767) (.mul (.mul (.atom entry1360) .one) expr10767)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr10767) (.mul (.mul (.atom entry1361) .one) expr10767)) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) expr10802) (.mul (.mul .one .one) expr10807)) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr10802) (.mul (.mul expr7851 .one) expr10807)) (.nat 2)),
  (.div (.add expr10819 expr10819) (.nat 2)), expr10727,
  (.div (.add expr10758 expr10757) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr10724) (.mul (.mul (.pow expr7851 2) .one) expr10724)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr10724) (.mul (.mul (.atom entry416) .one) expr10724)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr10724) (.mul (.mul (.atom entry1358) .one) expr10724)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr10724) (.mul (.mul (.atom entry1353) .one) expr10724)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr10724) (.mul (.mul (.atom entry1360) .one) expr10724)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr10724) (.mul (.mul (.atom entry1361) .one) expr10724)) (.nat 2)), (.div (.add expr10852 expr10852) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr10851) (.mul (.mul expr7851 .one) expr10851)) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry1210) (.mul (.arg (.name .D)) (.atom entry360))) (.mul (.arg (.name .E)) (.atom entry383)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry1243) (.mul (.arg (.name .D)) (.atom entry364))) (.mul (.arg (.name .E)) (.atom entry387))))) (.nat 2)),
  (.div (.add expr10875 expr10875) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr8484) (.mul (.mul .one .one) expr8484)) (.nat 2))]
def expr10911 : Term Entry := (.sub (.sub (.atom entry1174) (.mul (.arg (.name .D)) (.atom entry355))) (.mul (.arg (.name .E)) (.atom entry378)))
def expr10912 : Term Entry := (.mul (.mul .one .one) expr10911)
def expr10923 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1178) (.mul (.arg (.name .D)) (.atom entry356))) (.mul (.arg (.name .E)) (.atom entry379))))
def expr10930 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1171) (.mul (.arg (.name .D)) (.atom entry354))) (.mul (.arg (.name .E)) (.atom entry377))))
def expr10937 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1290) (.mul (.arg (.name .D)) (.atom entry372))) (.mul (.arg (.name .E)) (.atom entry395))))
def expr10943 : Term Entry := (.sub (.sub (.atom entry1167) (.mul (.arg (.name .D)) (.atom entry353))) (.mul (.arg (.name .E)) (.atom entry376)))
def expr10944 : Term Entry := (.mul (.mul .one .one) expr10943)
def expr10978 : Term Entry := (.sub (.sub (.atom entry1160) (.mul (.arg (.name .D)) (.atom entry351))) (.mul (.arg (.name .E)) (.atom entry374)))
def expr10979 : Term Entry := (.mul (.mul .one .one) expr10978)
def expr10990 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1164) (.mul (.arg (.name .D)) (.atom entry352))) (.mul (.arg (.name .E)) (.atom entry375))))
def expr10997 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1157) (.mul (.arg (.name .D)) (.atom entry350))) (.mul (.arg (.name .E)) (.atom entry373))))
def traceBlocks2832 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one expr7851) expr8484) (.mul (.mul expr7851 .one) expr8484)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr8484) (.mul (.mul (.pow expr7851 2) .one) expr8484)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr8484) (.mul (.mul (.atom entry416) .one) expr8484)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr8484) (.mul (.mul (.atom entry1358) .one) expr8484)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr8484) (.mul (.mul (.atom entry1353) .one) expr8484)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr8484) (.mul (.mul (.atom entry1360) .one) expr8484)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr8484) (.mul (.mul (.atom entry1361) .one) expr8484)) (.nat 2)), (.div (.add expr10912 expr10912) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr10911) (.mul (.mul expr7851 .one) expr10911)) (.nat 2)), (.div (.add expr10923 expr10923) (.nat 2)),
  (.div (.add expr10930 expr10930) (.nat 2)), (.div (.add expr10937 expr10937) (.nat 2)),
  (.div (.add expr10944 expr10944) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr10943) (.mul (.mul expr7851 .one) expr10943)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr10943) (.mul (.mul (.pow expr7851 2) .one) expr10943)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr10943) (.mul (.mul (.atom entry416) .one) expr10943)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr10943) (.mul (.mul (.atom entry1358) .one) expr10943)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr10943) (.mul (.mul (.atom entry1353) .one) expr10943)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr10943) (.mul (.mul (.atom entry1360) .one) expr10943)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr10943) (.mul (.mul (.atom entry1361) .one) expr10943)) (.nat 2)),
  (.div (.add expr10979 expr10979) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr10978) (.mul (.mul expr7851 .one) expr10978)) (.nat 2)),
  (.div (.add expr10990 expr10990) (.nat 2)), (.div (.add expr10997 expr10997) (.nat 2))]
def expr11016 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1287) (.mul (.arg (.name .D)) (.atom entry369))) (.mul (.arg (.name .E)) (.atom entry392))))
def expr11020 : Term Entry := (.mul (.mul .one .one) (.atom entry302))
def expr11027 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry302))
def traceBlocks2856 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry1288) (.mul (.arg (.name .D)) (.atom entry370))) (.mul (.arg (.name .E)) (.atom entry393)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry1289) (.mul (.arg (.name .D)) (.atom entry371))) (.mul (.arg (.name .E)) (.atom entry394))))) (.nat 2)), (.div (.add expr11016 expr11016) (.nat 2)),
  (.div (.add expr11020 expr11020) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry302)) (.mul (.mul .one expr7851) (.atom entry302))) (.nat 2)),
  (.div (.add expr11027 expr11027) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry302)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9291 (.atom entry302)) (.mul expr9293 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9297 (.atom entry302)) (.mul expr9297 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry302)) (.mul (.mul .one (.atom entry416)) (.atom entry302))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry302)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9311 (.atom entry302)) (.mul expr9313 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry302)) (.mul expr1899 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry302)) (.mul (.mul .one (.atom entry1358)) (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry302)) (.mul expr9326 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9330 (.atom entry302)) (.mul expr9332 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry302)) (.mul expr1943 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry302)) (.mul expr1947 (.atom entry302))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry302)) (.mul (.mul .one (.atom entry1353)) (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9349 (.atom entry302)) (.mul expr9351 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9355 (.atom entry302)) (.mul expr9357 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9361 (.atom entry302)) (.mul expr9363 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9367 (.atom entry302)) (.mul expr9369 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9373 (.atom entry302)) (.mul expr9373 (.atom entry302))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry302)) (.mul (.mul .one (.atom entry1360)) (.atom entry302))) (.nat 2))]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows14

/- Erdos1020General/CodeRows15.lean -/
section FileCodeRows15
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr11157 : Term Entry := (.mul (.mul .one .one) (.atom entry297))
def expr11160 : Term Entry := (.mul (.mul .one expr7851) (.atom entry297))
def expr11161 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry297))
def expr11189 : Term Entry := (.mul (.mul .one .one) (.atom entry295))
def expr11191 : Term Entry := (.div (.add expr11189 expr11189) (.nat 2))
def traceBlocks2880 : List (Term Entry) := [
  (.div (.add (.mul expr9383 (.atom entry302)) (.mul expr9385 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9389 (.atom entry302)) (.mul expr9391 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry302)) (.mul expr9397 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry302)) (.mul expr9403 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9407 (.atom entry302)) (.mul expr9409 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry302)) (.mul expr9413 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry302)) (.mul (.mul .one (.atom entry1361)) (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry302)) (.mul expr9425 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9429 (.atom entry302)) (.mul expr9431 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry302)) (.mul expr9437 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry302)) (.mul expr9443 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9447 (.atom entry302)) (.mul expr9449 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry302)) (.mul expr9455 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry302)) (.mul expr9459 (.atom entry302))) (.nat 2)),
  (.div (.add expr11157 expr11157) (.nat 2)), (.div (.add expr11160 expr11161) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry297)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry297))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry297)) (.mul (.mul (.atom entry416) .one) (.atom entry297))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry297)) (.mul (.mul (.atom entry1358) .one) (.atom entry297))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry297)) (.mul (.mul (.atom entry1353) .one) (.atom entry297))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry297)) (.mul (.mul (.atom entry1360) .one) (.atom entry297))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry297)) (.mul (.mul (.atom entry1361) .one) (.atom entry297))) (.nat 2)),
  expr11191, (.div (.add expr11161 expr11160) (.nat 2))]
def expr11194 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry297))
def expr11221 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry295))
def expr11222 : Term Entry := (.mul (.mul .one expr7851) (.atom entry295))
def expr11225 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry295))
def expr11229 : Term Entry := (.mul (.mul .one .one) (.atom entry301))
def expr11271 : Term Entry := (.mul (.mul .one .one) (.atom entry300))
def traceBlocks2904 : List (Term Entry) := [
  (.div (.add expr11194 expr11194) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry297)) (.mul expr9291 (.atom entry297))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry297)) (.mul (.mul (.atom entry416) expr7851) (.atom entry297))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry297)) (.mul expr9324 (.atom entry297))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry297)) (.mul expr9349 (.atom entry297))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry297)) (.mul expr9383 (.atom entry297))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry297)) (.mul expr9423 (.atom entry297))) (.nat 2)), (.div (.add expr11221 expr11222) (.nat 2)),
  (.div (.add expr11225 expr11225) (.nat 2)), (.div (.add expr11229 expr11229) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry301)) (.mul (.mul expr7851 .one) (.atom entry301))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry301)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry301))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry301)) (.mul (.mul (.atom entry416) .one) (.atom entry301))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry301)) (.mul (.mul (.atom entry1358) .one) (.atom entry301))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry301)) (.mul (.mul (.atom entry1353) .one) (.atom entry301))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry301)) (.mul (.mul (.atom entry1360) .one) (.atom entry301))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry301)) (.mul (.mul (.atom entry1361) .one) (.atom entry301))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry299)) (.mul (.mul .one .one) (.atom entry296))) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry299)) (.mul (.mul expr7851 .one) (.atom entry296))) (.nat 2)), (.div (.add expr11271 expr11271) (.nat 2)),
  expr11191, (.div (.add expr11222 expr11221) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry295)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry295))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry295)) (.mul (.mul (.atom entry416) .one) (.atom entry295))) (.nat 2))]
def expr11301 : Term Entry := (.mul (.mul .one .one) (.atom entry293))
def expr11315 : Term Entry := (.mul (.mul .one .one) (.atom entry292))
def expr11318 : Term Entry := (.mul (.mul .one .one) (.atom entry291))
def expr11320 : Term Entry := (.div (.add expr11318 expr11318) (.nat 2))
def expr11321 : Term Entry := (.mul (.mul .one expr7851) (.atom entry291))
def expr11322 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry291))
def expr11329 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry291))
def expr11330 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry291))
def expr11333 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry291))
def expr11334 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry291))
def expr11341 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry291))
def expr11342 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry291))
def expr11345 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry291))
def expr11346 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry291))
def expr11350 : Term Entry := (.mul (.mul .one .one) (.atom entry289))
def expr11352 : Term Entry := (.div (.add expr11350 expr11350) (.nat 2))
def expr11356 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry289)) (.mul (.mul expr7851 .one) (.atom entry289))) (.nat 2))
def expr11358 : Term Entry := (.mul (.mul .one .one) (.atom entry290))
def expr11362 : Term Entry := (.mul (.mul .one .one) (.atom entry288))
def expr11364 : Term Entry := (.div (.add expr11362 expr11362) (.nat 2))
def expr11366 : Term Entry := (.mul (.mul .one .one) (.atom entry306))
def expr11370 : Term Entry := (.mul (.mul .one .one) (.atom entry287))
def traceBlocks2928 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry295)) (.mul (.mul (.atom entry1358) .one) (.atom entry295))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry295)) (.mul (.mul (.atom entry1353) .one) (.atom entry295))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry295)) (.mul (.mul (.atom entry1360) .one) (.atom entry295))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry295)) (.mul (.mul (.atom entry1361) .one) (.atom entry295))) (.nat 2)),
  (.div (.add expr11301 expr11301) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry293)) (.mul (.mul expr7851 .one) (.atom entry293))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry294)) (.mul (.mul .one .one) (.atom entry298))) (.nat 2)), (.div (.add expr11315 expr11315) (.nat 2)),
  expr11320, (.div (.add expr11321 expr11322) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry291)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry291))) (.nat 2)), (.div (.add expr11329 expr11330) (.nat 2)),
  (.div (.add expr11333 expr11334) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry291)) (.mul (.mul (.atom entry1353) .one) (.atom entry291))) (.nat 2)),
  (.div (.add expr11341 expr11342) (.nat 2)), (.div (.add expr11345 expr11346) (.nat 2)),
  expr11352, expr11356,
  (.div (.add expr11358 expr11358) (.nat 2)), expr11364,
  (.div (.add expr11366 expr11366) (.nat 2)), (.div (.add expr11370 expr11370) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry287)) (.mul (.mul expr7851 .one) (.atom entry287))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry287)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry287))) (.nat 2))]
def expr11402 : Term Entry := (.mul (.mul .one .one) (.atom entry285))
def expr11410 : Term Entry := (.mul (.mul .one .one) (.atom entry286))
def expr11414 : Term Entry := (.mul (.mul .one .one) (.atom entry284))
def expr11424 : Term Entry := (.mul (.mul .one .one) (.atom entry303))
def expr11429 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry291))
def traceBlocks2952 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry287)) (.mul (.mul (.atom entry416) .one) (.atom entry287))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry287)) (.mul (.mul (.atom entry1358) .one) (.atom entry287))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry287)) (.mul (.mul (.atom entry1353) .one) (.atom entry287))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry287)) (.mul (.mul (.atom entry1360) .one) (.atom entry287))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry287)) (.mul (.mul (.atom entry1361) .one) (.atom entry287))) (.nat 2)), (.div (.add expr11402 expr11402) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry285)) (.mul (.mul expr7851 .one) (.atom entry285))) (.nat 2)), (.div (.add expr11410 expr11410) (.nat 2)),
  (.div (.add expr11414 expr11414) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry304)) (.mul (.mul .one .one) (.atom entry305))) (.nat 2)),
  (.div (.add expr11424 expr11424) (.nat 2)), expr11320,
  (.div (.add expr11322 expr11321) (.nat 2)), (.div (.add expr11429 expr11429) (.nat 2)),
  (.div (.add expr11330 expr11329) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry291)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry291))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry291)) (.mul expr1899 (.atom entry291))) (.nat 2)), (.div (.add expr11334 expr11333) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry291)) (.mul expr9326 (.atom entry291))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry291)) (.mul expr1943 (.atom entry291))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry291)) (.mul expr1947 (.atom entry291))) (.nat 2)), (.div (.add expr11342 expr11341) (.nat 2)),
  (.div (.add (.mul expr9383 (.atom entry291)) (.mul expr9385 (.atom entry291))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry291)) (.mul expr9397 (.atom entry291))) (.nat 2))]
def expr11509 : Term Entry := (.mul (.mul .one .one) (.atom entry325))
def expr11516 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry325))
def traceBlocks2976 : List (Term Entry) := [
  (.div (.add (.mul expr9401 (.atom entry291)) (.mul expr9403 (.atom entry291))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry291)) (.mul expr9413 (.atom entry291))) (.nat 2)),
  (.div (.add expr11346 expr11345) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry291)) (.mul expr9425 (.atom entry291))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry291)) (.mul expr9437 (.atom entry291))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry291)) (.mul expr9443 (.atom entry291))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry291)) (.mul expr9455 (.atom entry291))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry291)) (.mul expr9459 (.atom entry291))) (.nat 2)),
  expr11352, expr11356,
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry289)) (.mul (.mul (.atom entry416) .one) (.atom entry289))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry289)) (.mul (.mul (.atom entry1358) .one) (.atom entry289))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry289)) (.mul (.mul (.atom entry1360) .one) (.atom entry289))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry289)) (.mul (.mul (.atom entry1361) .one) (.atom entry289))) (.nat 2)),
  expr11364, (.div (.add expr11509 expr11509) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry325)) (.mul (.mul .one expr7851) (.atom entry325))) (.nat 2)), (.div (.add expr11516 expr11516) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry325)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9291 (.atom entry325)) (.mul expr9293 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9297 (.atom entry325)) (.mul expr9297 (.atom entry325))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry325)) (.mul (.mul .one (.atom entry416)) (.atom entry325))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry325)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9311 (.atom entry325)) (.mul expr9313 (.atom entry325))) (.nat 2))]
def traceBlocks3000 : List (Term Entry) := [
  (.div (.add (.mul expr1899 (.atom entry325)) (.mul expr1899 (.atom entry325))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry325)) (.mul (.mul .one (.atom entry1358)) (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry325)) (.mul expr9326 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9330 (.atom entry325)) (.mul expr9332 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry325)) (.mul expr1943 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry325)) (.mul expr1947 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry325)) (.mul (.mul .one (.atom entry1353)) (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9349 (.atom entry325)) (.mul expr9351 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9355 (.atom entry325)) (.mul expr9357 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9361 (.atom entry325)) (.mul expr9363 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9367 (.atom entry325)) (.mul expr9369 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9373 (.atom entry325)) (.mul expr9373 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry325)) (.mul (.mul .one (.atom entry1360)) (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry325)) (.mul expr9385 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9389 (.atom entry325)) (.mul expr9391 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry325)) (.mul expr9397 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry325)) (.mul expr9403 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9407 (.atom entry325)) (.mul expr9409 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry325)) (.mul expr9413 (.atom entry325))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry325)) (.mul (.mul .one (.atom entry1361)) (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry325)) (.mul expr9425 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9429 (.atom entry325)) (.mul expr9431 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry325)) (.mul expr9437 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry325)) (.mul expr9443 (.atom entry325))) (.nat 2))]
def expr11646 : Term Entry := (.mul (.mul .one .one) (.atom entry320))
def expr11649 : Term Entry := (.mul (.mul .one expr7851) (.atom entry320))
def expr11650 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry320))
def expr11678 : Term Entry := (.mul (.mul .one .one) (.atom entry318))
def expr11680 : Term Entry := (.div (.add expr11678 expr11678) (.nat 2))
def expr11683 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry320))
def expr11710 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry318))
def expr11711 : Term Entry := (.mul (.mul .one expr7851) (.atom entry318))
def expr11714 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry318))
def expr11718 : Term Entry := (.mul (.mul .one .one) (.atom entry324))
def traceBlocks3024 : List (Term Entry) := [
  (.div (.add (.mul expr9447 (.atom entry325)) (.mul expr9449 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry325)) (.mul expr9455 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry325)) (.mul expr9459 (.atom entry325))) (.nat 2)), (.div (.add expr11646 expr11646) (.nat 2)),
  (.div (.add expr11649 expr11650) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry320)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry320))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry320)) (.mul (.mul (.atom entry416) .one) (.atom entry320))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry320)) (.mul (.mul (.atom entry1358) .one) (.atom entry320))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry320)) (.mul (.mul (.atom entry1353) .one) (.atom entry320))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry320)) (.mul (.mul (.atom entry1360) .one) (.atom entry320))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry320)) (.mul (.mul (.atom entry1361) .one) (.atom entry320))) (.nat 2)), expr11680,
  (.div (.add expr11650 expr11649) (.nat 2)), (.div (.add expr11683 expr11683) (.nat 2)),
  (.div (.add (.mul expr9293 (.atom entry320)) (.mul expr9291 (.atom entry320))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry320)) (.mul (.mul (.atom entry416) expr7851) (.atom entry320))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry320)) (.mul expr9324 (.atom entry320))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry320)) (.mul expr9349 (.atom entry320))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry320)) (.mul expr9383 (.atom entry320))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry320)) (.mul expr9423 (.atom entry320))) (.nat 2)),
  (.div (.add expr11710 expr11711) (.nat 2)), (.div (.add expr11714 expr11714) (.nat 2)),
  (.div (.add expr11718 expr11718) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry324)) (.mul (.mul expr7851 .one) (.atom entry324))) (.nat 2))]
def expr11760 : Term Entry := (.mul (.mul .one .one) (.atom entry323))
def expr11790 : Term Entry := (.mul (.mul .one .one) (.atom entry316))
def expr11804 : Term Entry := (.mul (.mul .one .one) (.atom entry315))
def expr11807 : Term Entry := (.mul (.mul .one .one) (.atom entry314))
def expr11809 : Term Entry := (.div (.add expr11807 expr11807) (.nat 2))
def expr11810 : Term Entry := (.mul (.mul .one expr7851) (.atom entry314))
def expr11811 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry314))
def traceBlocks3048 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry324)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry324))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry324)) (.mul (.mul (.atom entry416) .one) (.atom entry324))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry324)) (.mul (.mul (.atom entry1358) .one) (.atom entry324))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry324)) (.mul (.mul (.atom entry1353) .one) (.atom entry324))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry324)) (.mul (.mul (.atom entry1360) .one) (.atom entry324))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry324)) (.mul (.mul (.atom entry1361) .one) (.atom entry324))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry322)) (.mul (.mul .one .one) (.atom entry319))) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry322)) (.mul (.mul expr7851 .one) (.atom entry319))) (.nat 2)),
  (.div (.add expr11760 expr11760) (.nat 2)), expr11680,
  (.div (.add expr11711 expr11710) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry318)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry318))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry318)) (.mul (.mul (.atom entry416) .one) (.atom entry318))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry318)) (.mul (.mul (.atom entry1358) .one) (.atom entry318))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry318)) (.mul (.mul (.atom entry1353) .one) (.atom entry318))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry318)) (.mul (.mul (.atom entry1360) .one) (.atom entry318))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry318)) (.mul (.mul (.atom entry1361) .one) (.atom entry318))) (.nat 2)), (.div (.add expr11790 expr11790) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry316)) (.mul (.mul expr7851 .one) (.atom entry316))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry317)) (.mul (.mul .one .one) (.atom entry321))) (.nat 2)),
  (.div (.add expr11804 expr11804) (.nat 2)), expr11809,
  (.div (.add expr11810 expr11811) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry314)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry314))) (.nat 2))]
def expr11818 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry314))
def expr11819 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry314))
def expr11822 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry314))
def expr11823 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry314))
def expr11830 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry314))
def expr11831 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry314))
def expr11834 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry314))
def expr11835 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry314))
def expr11839 : Term Entry := (.mul (.mul .one .one) (.atom entry312))
def expr11841 : Term Entry := (.div (.add expr11839 expr11839) (.nat 2))
def expr11845 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry312)) (.mul (.mul expr7851 .one) (.atom entry312))) (.nat 2))
def expr11847 : Term Entry := (.mul (.mul .one .one) (.atom entry313))
def expr11851 : Term Entry := (.mul (.mul .one .one) (.atom entry311))
def expr11853 : Term Entry := (.div (.add expr11851 expr11851) (.nat 2))
def expr11855 : Term Entry := (.mul (.mul .one .one) (.atom entry329))
def expr11859 : Term Entry := (.mul (.mul .one .one) (.atom entry310))
def expr11891 : Term Entry := (.mul (.mul .one .one) (.atom entry308))
def expr11899 : Term Entry := (.mul (.mul .one .one) (.atom entry309))
def expr11903 : Term Entry := (.mul (.mul .one .one) (.atom entry307))
def expr11913 : Term Entry := (.mul (.mul .one .one) (.atom entry326))
def traceBlocks3072 : List (Term Entry) := [
  (.div (.add expr11818 expr11819) (.nat 2)), (.div (.add expr11822 expr11823) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry314)) (.mul (.mul (.atom entry1353) .one) (.atom entry314))) (.nat 2)), (.div (.add expr11830 expr11831) (.nat 2)),
  (.div (.add expr11834 expr11835) (.nat 2)), expr11841,
  expr11845, (.div (.add expr11847 expr11847) (.nat 2)),
  expr11853, (.div (.add expr11855 expr11855) (.nat 2)),
  (.div (.add expr11859 expr11859) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry310)) (.mul (.mul expr7851 .one) (.atom entry310))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry310)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry310))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry310)) (.mul (.mul (.atom entry416) .one) (.atom entry310))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry310)) (.mul (.mul (.atom entry1358) .one) (.atom entry310))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry310)) (.mul (.mul (.atom entry1353) .one) (.atom entry310))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry310)) (.mul (.mul (.atom entry1360) .one) (.atom entry310))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry310)) (.mul (.mul (.atom entry1361) .one) (.atom entry310))) (.nat 2)),
  (.div (.add expr11891 expr11891) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry308)) (.mul (.mul expr7851 .one) (.atom entry308))) (.nat 2)),
  (.div (.add expr11899 expr11899) (.nat 2)), (.div (.add expr11903 expr11903) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry327)) (.mul (.mul .one .one) (.atom entry328))) (.nat 2)), (.div (.add expr11913 expr11913) (.nat 2))]
def expr11917 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry340))
def expr11918 : Term Entry := (.mul (.mul .one expr7851) (.atom entry340))
def expr11921 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry340))
def expr11949 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry337))
def expr11950 : Term Entry := (.mul (.mul .one expr7851) (.atom entry337))
def expr11953 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry337))
def expr11962 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry335))
def expr11963 : Term Entry := (.mul (.mul .one expr7851) (.atom entry335))
def expr11967 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry333))
def expr11968 : Term Entry := (.mul (.mul .one expr7851) (.atom entry333))
def expr11977 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry346))
def expr11980 : Term Entry := (.mul (.mul .one .one) (.atom entry340))
def expr12009 : Term Entry := (.mul (.mul .one .one) (.atom entry337))
def expr12011 : Term Entry := (.div (.add expr12009 expr12009) (.nat 2))
def traceBlocks3096 : List (Term Entry) := [
  (.div (.add expr11917 expr11918) (.nat 2)), (.div (.add expr11921 expr11921) (.nat 2)),
  (.div (.add (.mul expr9293 (.atom entry340)) (.mul expr9291 (.atom entry340))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry340)) (.mul (.mul (.atom entry416) expr7851) (.atom entry340))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry340)) (.mul expr9324 (.atom entry340))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry340)) (.mul expr9349 (.atom entry340))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry340)) (.mul expr9383 (.atom entry340))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry340)) (.mul expr9423 (.atom entry340))) (.nat 2)),
  (.div (.add expr11949 expr11950) (.nat 2)), (.div (.add expr11953 expr11953) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry339)) (.mul (.mul .one expr7851) (.atom entry339))) (.nat 2)), (.div (.add expr11962 expr11963) (.nat 2)),
  (.div (.add expr11967 expr11968) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry331)) (.mul (.mul .one expr7851) (.atom entry331))) (.nat 2)),
  (.div (.add expr11977 expr11977) (.nat 2)), (.div (.add expr11980 expr11980) (.nat 2)),
  (.div (.add expr11918 expr11917) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry340)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry340))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry340)) (.mul (.mul (.atom entry416) .one) (.atom entry340))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry340)) (.mul (.mul (.atom entry1358) .one) (.atom entry340))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry340)) (.mul (.mul (.atom entry1353) .one) (.atom entry340))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry340)) (.mul (.mul (.atom entry1360) .one) (.atom entry340))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry340)) (.mul (.mul (.atom entry1361) .one) (.atom entry340))) (.nat 2)), expr12011]
def expr12013 : Term Entry := (.div (.add expr11950 expr11949) (.nat 2))

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows15
