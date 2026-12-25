module

public import Vendor.Erdos1020General.Group33CodeRows16
public import Vendor.Erdos1020General.CodeReflexive

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/CodeRows21.lean -/
section FileCodeRows21
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr17200 : Term Entry := (.mul (.mul .one .one) (.atom entry255))
def expr17230 : Term Entry := (.mul (.mul .one .one) (.atom entry248))
def expr17244 : Term Entry := (.mul (.mul .one .one) (.atom entry247))
def expr17248 : Term Entry := (.mul (.mul .one .one) (.atom entry245))
def traceBlocks4296 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry256)) (.mul (.mul (.atom entry1361) .one) (.atom entry256))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry254)) (.mul (.mul .one .one) (.atom entry251))) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry254)) (.mul (.mul expr7851 .one) (.atom entry251))) (.nat 2)), (.div (.add expr17200 expr17200) (.nat 2)),
  expr17121, (.div (.add expr17152 expr17151) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry250)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry250))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry250)) (.mul (.mul (.atom entry416) .one) (.atom entry250))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry250)) (.mul (.mul (.atom entry1358) .one) (.atom entry250))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry250)) (.mul (.mul (.atom entry1353) .one) (.atom entry250))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry250)) (.mul (.mul (.atom entry1360) .one) (.atom entry250))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry250)) (.mul (.mul (.atom entry1361) .one) (.atom entry250))) (.nat 2)),
  (.div (.add expr17230 expr17230) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry248)) (.mul (.mul expr7851 .one) (.atom entry248))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry249)) (.mul (.mul .one .one) (.atom entry253))) (.nat 2)), (.div (.add expr17244 expr17244) (.nat 2)),
  (.div (.add expr17248 expr17248) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry245)) (.mul (.mul expr7851 .one) (.atom entry245))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry245)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry245))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry245)) (.mul (.mul (.atom entry416) .one) (.atom entry245))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry245)) (.mul (.mul (.atom entry1358) .one) (.atom entry245))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry245)) (.mul (.mul (.atom entry1353) .one) (.atom entry245))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry245)) (.mul (.mul (.atom entry1360) .one) (.atom entry245))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry245)) (.mul (.mul (.atom entry1361) .one) (.atom entry245))) (.nat 2))]
def expr17280 : Term Entry := (.mul (.mul .one .one) (.atom entry243))
def expr17288 : Term Entry := (.mul (.mul .one .one) (.atom entry244))
def expr17292 : Term Entry := (.mul (.mul .one .one) (.atom entry242))
def expr17296 : Term Entry := (.mul (.mul .one .one) (.atom entry263))
def expr17300 : Term Entry := (.mul (.mul .one .one) (.atom entry241))
def expr17332 : Term Entry := (.mul (.mul .one .one) (.atom entry239))
def expr17340 : Term Entry := (.mul (.mul .one .one) (.atom entry240))
def expr17344 : Term Entry := (.mul (.mul .one .one) (.atom entry238))
def expr17354 : Term Entry := (.mul (.mul .one .one) (.atom entry260))
def expr17357 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry274))
def expr17358 : Term Entry := (.mul (.mul .one expr7851) (.atom entry274))
def expr17361 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry274))
def traceBlocks4320 : List (Term Entry) := [
  (.div (.add expr17280 expr17280) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry243)) (.mul (.mul expr7851 .one) (.atom entry243))) (.nat 2)),
  (.div (.add expr17288 expr17288) (.nat 2)), (.div (.add expr17292 expr17292) (.nat 2)),
  (.div (.add expr17296 expr17296) (.nat 2)), (.div (.add expr17300 expr17300) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry241)) (.mul (.mul expr7851 .one) (.atom entry241))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry241)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry241))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry241)) (.mul (.mul (.atom entry416) .one) (.atom entry241))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry241)) (.mul (.mul (.atom entry1358) .one) (.atom entry241))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry241)) (.mul (.mul (.atom entry1353) .one) (.atom entry241))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry241)) (.mul (.mul (.atom entry1360) .one) (.atom entry241))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry241)) (.mul (.mul (.atom entry1361) .one) (.atom entry241))) (.nat 2)), (.div (.add expr17332 expr17332) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry239)) (.mul (.mul expr7851 .one) (.atom entry239))) (.nat 2)), (.div (.add expr17340 expr17340) (.nat 2)),
  (.div (.add expr17344 expr17344) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry261)) (.mul (.mul .one .one) (.atom entry262))) (.nat 2)),
  (.div (.add expr17354 expr17354) (.nat 2)), (.div (.add expr17357 expr17358) (.nat 2)),
  (.div (.add expr17361 expr17361) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry274)) (.mul expr9291 (.atom entry274))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry274)) (.mul (.mul (.atom entry416) expr7851) (.atom entry274))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry274)) (.mul expr9324 (.atom entry274))) (.nat 2))]
def expr17389 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry271))
def expr17390 : Term Entry := (.mul (.mul .one expr7851) (.atom entry271))
def expr17393 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry271))
def expr17402 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry269))
def expr17403 : Term Entry := (.mul (.mul .one expr7851) (.atom entry269))
def expr17416 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry280))
def expr17419 : Term Entry := (.mul (.mul .one .one) (.atom entry274))
def expr17448 : Term Entry := (.mul (.mul .one .one) (.atom entry271))
def expr17450 : Term Entry := (.div (.add expr17448 expr17448) (.nat 2))
def expr17452 : Term Entry := (.div (.add expr17390 expr17389) (.nat 2))
def expr17453 : Term Entry := (.mul (.mul .one .one) (.atom entry273))
def expr17456 : Term Entry := (.mul (.mul .one .one) (.atom entry269))
def expr17458 : Term Entry := (.div (.add expr17456 expr17456) (.nat 2))
def expr17459 : Term Entry := (.mul (.mul .one .one) (.atom entry267))
def expr17462 : Term Entry := (.mul (.mul .one .one) (.atom entry265))
def traceBlocks4344 : List (Term Entry) := [
  (.div (.add (.mul expr9351 (.atom entry274)) (.mul expr9349 (.atom entry274))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry274)) (.mul expr9383 (.atom entry274))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry274)) (.mul expr9423 (.atom entry274))) (.nat 2)), (.div (.add expr17389 expr17390) (.nat 2)),
  (.div (.add expr17393 expr17393) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry273)) (.mul (.mul .one expr7851) (.atom entry273))) (.nat 2)),
  (.div (.add expr17402 expr17403) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry267)) (.mul (.mul .one expr7851) (.atom entry267))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry265)) (.mul (.mul .one expr7851) (.atom entry265))) (.nat 2)), (.div (.add expr17416 expr17416) (.nat 2)),
  (.div (.add expr17419 expr17419) (.nat 2)), (.div (.add expr17358 expr17357) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry274)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry274))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry274)) (.mul (.mul (.atom entry416) .one) (.atom entry274))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry274)) (.mul (.mul (.atom entry1358) .one) (.atom entry274))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry274)) (.mul (.mul (.atom entry1353) .one) (.atom entry274))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry274)) (.mul (.mul (.atom entry1360) .one) (.atom entry274))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry274)) (.mul (.mul (.atom entry1361) .one) (.atom entry274))) (.nat 2)),
  expr17450, expr17452,
  (.div (.add expr17453 expr17453) (.nat 2)), expr17458,
  (.div (.add expr17459 expr17459) (.nat 2)), (.div (.add expr17462 expr17462) (.nat 2))]
def expr17468 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry280)) (.mul (.mul expr7851 .one) (.atom entry280))) (.nat 2))
def expr17469 : Term Entry := (.mul (.mul .one .one) (.atom entry280))
def expr17471 : Term Entry := (.div (.add expr17469 expr17469) (.nat 2))
def expr17497 : Term Entry := (.mul (.mul .one .one) (.atom entry278))
def expr17499 : Term Entry := (.div (.add expr17497 expr17497) (.nat 2))
def expr17503 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry278)) (.mul (.mul expr7851 .one) (.atom entry278))) (.nat 2))
def expr17505 : Term Entry := (.mul (.mul .one .one) (.atom entry279))
def expr17509 : Term Entry := (.mul (.mul .one .one) (.atom entry277))
def expr17511 : Term Entry := (.div (.add expr17509 expr17509) (.nat 2))
def expr17513 : Term Entry := (.mul (.mul .one .one) (.atom entry276))
def expr17517 : Term Entry := (.mul (.mul .one .one) (.atom entry275))
def expr17524 : Term Entry := (.mul (.mul .one .one) (.atom entry282))
def expr17527 : Term Entry := (.mul (.mul .one .one) (.atom entry283))
def traceBlocks4368 : List (Term Entry) := [
  expr17468, expr17471,
  expr17471, expr17468,
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry280)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry280))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry280)) (.mul (.mul (.atom entry416) .one) (.atom entry280))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry280)) (.mul (.mul (.atom entry1358) .one) (.atom entry280))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry280)) (.mul (.mul (.atom entry1353) .one) (.atom entry280))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry280)) (.mul (.mul (.atom entry1360) .one) (.atom entry280))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry280)) (.mul (.mul (.atom entry1361) .one) (.atom entry280))) (.nat 2)),
  expr17499, expr17503,
  (.div (.add expr17505 expr17505) (.nat 2)), expr17511,
  (.div (.add expr17513 expr17513) (.nat 2)), (.div (.add expr17517 expr17517) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry282)) (.mul (.mul expr7851 .one) (.atom entry282))) (.nat 2)), (.div (.add expr17524 expr17524) (.nat 2)),
  (.div (.add expr17527 expr17527) (.nat 2)), expr17450,
  expr17452, (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry271)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry271))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry271)) (.mul (.mul (.atom entry416) .one) (.atom entry271))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry271)) (.mul (.mul (.atom entry1358) .one) (.atom entry271))) (.nat 2))]
def expr17563 : Term Entry := (.mul (.mul .one .one) (.atom entry268))
def expr17567 : Term Entry := (.mul (.mul .one .one) (.atom entry266))
def expr17571 : Term Entry := (.mul (.mul .one .one) (.atom entry264))
def expr17575 : Term Entry := (.mul (.mul .one .one) (.atom entry281))
def expr17581 : Term Entry := (.sub (.sub (.atom entry1004) (.mul (.arg (.name .E)) (.atom entry233))) (.mul (.arg (.name .T1)) (.atom entry259)))
def expr17582 : Term Entry := (.mul (.mul .one .one) expr17581)
def expr17589 : Term Entry := (.mul (.mul expr7851 expr7851) expr17581)
def traceBlocks4392 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry271)) (.mul (.mul (.atom entry1353) .one) (.atom entry271))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry271)) (.mul (.mul (.atom entry1360) .one) (.atom entry271))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry271)) (.mul (.mul (.atom entry1361) .one) (.atom entry271))) (.nat 2)), expr17458,
  (.div (.add expr17403 expr17402) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry270)) (.mul (.mul .one .one) (.atom entry272))) (.nat 2)),
  (.div (.add expr17563 expr17563) (.nat 2)), (.div (.add expr17567 expr17567) (.nat 2)),
  (.div (.add expr17571 expr17571) (.nat 2)), expr17503,
  expr17499, (.div (.add expr17575 expr17575) (.nat 2)),
  expr17511, (.div (.add expr17582 expr17582) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) expr17581) (.mul (.mul .one expr7851) expr17581)) (.nat 2)), (.div (.add expr17589 expr17589) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) expr17581) (.mul (.mul .one (.pow expr7851 2)) expr17581)) (.nat 2)), (.div (.add (.mul expr9291 expr17581) (.mul expr9293 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9297 expr17581) (.mul expr9297 expr17581)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) expr17581) (.mul (.mul .one (.atom entry416)) expr17581)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) expr17581) (.mul (.mul expr7851 (.atom entry416)) expr17581)) (.nat 2)), (.div (.add (.mul expr9311 expr17581) (.mul expr9313 expr17581)) (.nat 2)),
  (.div (.add (.mul expr1899 expr17581) (.mul expr1899 expr17581)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) expr17581) (.mul (.mul .one (.atom entry1358)) expr17581)) (.nat 2))]
def traceBlocks4416 : List (Term Entry) := [
  (.div (.add (.mul expr9324 expr17581) (.mul expr9326 expr17581)) (.nat 2)), (.div (.add (.mul expr9330 expr17581) (.mul expr9332 expr17581)) (.nat 2)),
  (.div (.add (.mul expr1941 expr17581) (.mul expr1943 expr17581)) (.nat 2)), (.div (.add (.mul expr1947 expr17581) (.mul expr1947 expr17581)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) expr17581) (.mul (.mul .one (.atom entry1353)) expr17581)) (.nat 2)), (.div (.add (.mul expr9349 expr17581) (.mul expr9351 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9355 expr17581) (.mul expr9357 expr17581)) (.nat 2)), (.div (.add (.mul expr9361 expr17581) (.mul expr9363 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9367 expr17581) (.mul expr9369 expr17581)) (.nat 2)), (.div (.add (.mul expr9373 expr17581) (.mul expr9373 expr17581)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) expr17581) (.mul (.mul .one (.atom entry1360)) expr17581)) (.nat 2)), (.div (.add (.mul expr9383 expr17581) (.mul expr9385 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9389 expr17581) (.mul expr9391 expr17581)) (.nat 2)), (.div (.add (.mul expr9395 expr17581) (.mul expr9397 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9401 expr17581) (.mul expr9403 expr17581)) (.nat 2)), (.div (.add (.mul expr9407 expr17581) (.mul expr9409 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9413 expr17581) (.mul expr9413 expr17581)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) expr17581) (.mul (.mul .one (.atom entry1361)) expr17581)) (.nat 2)),
  (.div (.add (.mul expr9423 expr17581) (.mul expr9425 expr17581)) (.nat 2)), (.div (.add (.mul expr9429 expr17581) (.mul expr9431 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9435 expr17581) (.mul expr9437 expr17581)) (.nat 2)), (.div (.add (.mul expr9441 expr17581) (.mul expr9443 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9447 expr17581) (.mul expr9449 expr17581)) (.nat 2)), (.div (.add (.mul expr9453 expr17581) (.mul expr9455 expr17581)) (.nat 2))]
def expr17721 : Term Entry := (.sub (.sub (.atom entry957) (.mul (.arg (.name .E)) (.atom entry228))) (.mul (.arg (.name .T1)) (.atom entry252)))
def expr17722 : Term Entry := (.mul (.mul .one .one) expr17721)
def expr17725 : Term Entry := (.mul (.mul .one expr7851) expr17721)
def expr17726 : Term Entry := (.mul (.mul expr7851 .one) expr17721)
def expr17756 : Term Entry := (.sub (.sub (.atom entry931) (.mul (.arg (.name .E)) (.atom entry226))) (.mul (.arg (.name .T1)) (.atom entry250)))
def expr17757 : Term Entry := (.mul (.mul .one .one) expr17756)
def expr17759 : Term Entry := (.div (.add expr17757 expr17757) (.nat 2))
def expr17762 : Term Entry := (.mul (.mul expr7851 expr7851) expr17721)
def expr17789 : Term Entry := (.mul (.mul expr7851 .one) expr17756)
def expr17790 : Term Entry := (.mul (.mul .one expr7851) expr17756)
def expr17793 : Term Entry := (.mul (.mul expr7851 expr7851) expr17756)
def expr17799 : Term Entry := (.sub (.sub (.atom entry979) (.mul (.arg (.name .E)) (.atom entry232))) (.mul (.arg (.name .T1)) (.atom entry256)))
def expr17800 : Term Entry := (.mul (.mul .one .one) expr17799)
def traceBlocks4440 : List (Term Entry) := [
  (.div (.add (.mul expr9459 expr17581) (.mul expr9459 expr17581)) (.nat 2)), (.div (.add expr17722 expr17722) (.nat 2)),
  (.div (.add expr17725 expr17726) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr17721) (.mul (.mul (.pow expr7851 2) .one) expr17721)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr17721) (.mul (.mul (.atom entry416) .one) expr17721)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr17721) (.mul (.mul (.atom entry1358) .one) expr17721)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr17721) (.mul (.mul (.atom entry1353) .one) expr17721)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr17721) (.mul (.mul (.atom entry1360) .one) expr17721)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr17721) (.mul (.mul (.atom entry1361) .one) expr17721)) (.nat 2)), expr17759,
  (.div (.add expr17726 expr17725) (.nat 2)), (.div (.add expr17762 expr17762) (.nat 2)),
  (.div (.add (.mul expr9293 expr17721) (.mul expr9291 expr17721)) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr17721) (.mul (.mul (.atom entry416) expr7851) expr17721)) (.nat 2)),
  (.div (.add (.mul expr9326 expr17721) (.mul expr9324 expr17721)) (.nat 2)), (.div (.add (.mul expr9351 expr17721) (.mul expr9349 expr17721)) (.nat 2)),
  (.div (.add (.mul expr9385 expr17721) (.mul expr9383 expr17721)) (.nat 2)), (.div (.add (.mul expr9425 expr17721) (.mul expr9423 expr17721)) (.nat 2)),
  (.div (.add expr17789 expr17790) (.nat 2)), (.div (.add expr17793 expr17793) (.nat 2)),
  (.div (.add expr17800 expr17800) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr17799) (.mul (.mul expr7851 .one) expr17799)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr17799) (.mul (.mul (.pow expr7851 2) .one) expr17799)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr17799) (.mul (.mul (.atom entry416) .one) expr17799)) (.nat 2))]
def expr17834 : Term Entry := (.sub (.sub (.atom entry964) (.mul (.arg (.name .E)) (.atom entry230))) (.mul (.arg (.name .T1)) (.atom entry254)))
def expr17839 : Term Entry := (.sub (.sub (.atom entry943) (.mul (.arg (.name .E)) (.atom entry227))) (.mul (.arg (.name .T1)) (.atom entry251)))
def expr17851 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry976) (.mul (.arg (.name .E)) (.atom entry231))) (.mul (.arg (.name .T1)) (.atom entry255))))
def expr17883 : Term Entry := (.sub (.sub (.atom entry916) (.mul (.arg (.name .E)) (.atom entry224))) (.mul (.arg (.name .T1)) (.atom entry248)))
def expr17884 : Term Entry := (.mul (.mul .one .one) expr17883)
def expr17907 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry911) (.mul (.arg (.name .E)) (.atom entry223))) (.mul (.arg (.name .T1)) (.atom entry247))))
def expr17913 : Term Entry := (.sub (.sub (.atom entry899) (.mul (.arg (.name .E)) (.atom entry222))) (.mul (.arg (.name .T1)) (.atom entry245)))
def expr17914 : Term Entry := (.mul (.mul .one .one) expr17913)
def traceBlocks4464 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr17799) (.mul (.mul (.atom entry1358) .one) expr17799)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr17799) (.mul (.mul (.atom entry1353) .one) expr17799)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr17799) (.mul (.mul (.atom entry1360) .one) expr17799)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr17799) (.mul (.mul (.atom entry1361) .one) expr17799)) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) expr17834) (.mul (.mul .one .one) expr17839)) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr17834) (.mul (.mul expr7851 .one) expr17839)) (.nat 2)),
  (.div (.add expr17851 expr17851) (.nat 2)), expr17759,
  (.div (.add expr17790 expr17789) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr17756) (.mul (.mul (.pow expr7851 2) .one) expr17756)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr17756) (.mul (.mul (.atom entry416) .one) expr17756)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr17756) (.mul (.mul (.atom entry1358) .one) expr17756)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr17756) (.mul (.mul (.atom entry1353) .one) expr17756)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr17756) (.mul (.mul (.atom entry1360) .one) expr17756)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr17756) (.mul (.mul (.atom entry1361) .one) expr17756)) (.nat 2)), (.div (.add expr17884 expr17884) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr17883) (.mul (.mul expr7851 .one) expr17883)) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry928) (.mul (.arg (.name .E)) (.atom entry225))) (.mul (.arg (.name .T1)) (.atom entry249)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry961) (.mul (.arg (.name .E)) (.atom entry229))) (.mul (.arg (.name .T1)) (.atom entry253))))) (.nat 2)),
  (.div (.add expr17907 expr17907) (.nat 2)), (.div (.add expr17914 expr17914) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr17913) (.mul (.mul expr7851 .one) expr17913)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr17913) (.mul (.mul (.pow expr7851 2) .one) expr17913)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr17913) (.mul (.mul (.atom entry416) .one) expr17913)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr17913) (.mul (.mul (.atom entry1358) .one) expr17913)) (.nat 2))]
def expr17948 : Term Entry := (.sub (.sub (.atom entry894) (.mul (.arg (.name .E)) (.atom entry220))) (.mul (.arg (.name .T1)) (.atom entry243)))
def expr17949 : Term Entry := (.mul (.mul .one .one) expr17948)
def expr17960 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry896) (.mul (.arg (.name .E)) (.atom entry221))) (.mul (.arg (.name .T1)) (.atom entry244))))
def expr17967 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry891) (.mul (.arg (.name .E)) (.atom entry219))) (.mul (.arg (.name .T1)) (.atom entry242))))
def expr17974 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1008) (.mul (.arg (.name .E)) (.atom entry237))) (.mul (.arg (.name .T1)) (.atom entry263))))
def expr17980 : Term Entry := (.sub (.sub (.atom entry887) (.mul (.arg (.name .E)) (.atom entry218))) (.mul (.arg (.name .T1)) (.atom entry241)))
def expr17981 : Term Entry := (.mul (.mul .one .one) expr17980)
def expr18015 : Term Entry := (.sub (.sub (.atom entry882) (.mul (.arg (.name .E)) (.atom entry216))) (.mul (.arg (.name .T1)) (.atom entry239)))
def expr18016 : Term Entry := (.mul (.mul .one .one) expr18015)
def expr18027 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry884) (.mul (.arg (.name .E)) (.atom entry217))) (.mul (.arg (.name .T1)) (.atom entry240))))
def expr18034 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry879) (.mul (.arg (.name .E)) (.atom entry215))) (.mul (.arg (.name .T1)) (.atom entry238))))
def expr18053 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1005) (.mul (.arg (.name .E)) (.atom entry234))) (.mul (.arg (.name .T1)) (.atom entry260))))
def traceBlocks4488 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr17913) (.mul (.mul (.atom entry1353) .one) expr17913)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr17913) (.mul (.mul (.atom entry1360) .one) expr17913)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr17913) (.mul (.mul (.atom entry1361) .one) expr17913)) (.nat 2)), (.div (.add expr17949 expr17949) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr17948) (.mul (.mul expr7851 .one) expr17948)) (.nat 2)), (.div (.add expr17960 expr17960) (.nat 2)),
  (.div (.add expr17967 expr17967) (.nat 2)), (.div (.add expr17974 expr17974) (.nat 2)),
  (.div (.add expr17981 expr17981) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr17980) (.mul (.mul expr7851 .one) expr17980)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr17980) (.mul (.mul (.pow expr7851 2) .one) expr17980)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr17980) (.mul (.mul (.atom entry416) .one) expr17980)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr17980) (.mul (.mul (.atom entry1358) .one) expr17980)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr17980) (.mul (.mul (.atom entry1353) .one) expr17980)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr17980) (.mul (.mul (.atom entry1360) .one) expr17980)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr17980) (.mul (.mul (.atom entry1361) .one) expr17980)) (.nat 2)),
  (.div (.add expr18016 expr18016) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr18015) (.mul (.mul expr7851 .one) expr18015)) (.nat 2)),
  (.div (.add expr18027 expr18027) (.nat 2)), (.div (.add expr18034 expr18034) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry1006) (.mul (.arg (.name .E)) (.atom entry235))) (.mul (.arg (.name .T1)) (.atom entry261)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry1007) (.mul (.arg (.name .E)) (.atom entry236))) (.mul (.arg (.name .T1)) (.atom entry262))))) (.nat 2)), (.div (.add expr18053 expr18053) (.nat 2)),
  expr7456, expr7462]
def expr18057 : Term Entry := (.div (.add (.mul expr7851 .one) (.mul .one expr7851)) (.nat 2))
def expr18059 : Term Entry := (.div (.add expr9326 expr9324) (.nat 2))
def expr18061 : Term Entry := (.div (.add (.mul expr7851 expr7851) (.mul expr7851 expr7851)) (.nat 2))
def expr18063 : Term Entry := (.div (.add (.mul (.atom entry1353) .one) (.mul .one (.atom entry1353))) (.nat 2))
def expr18065 : Term Entry := (.div (.add expr9367 expr9369) (.nat 2))
def expr18067 : Term Entry := (.div (.add expr9349 expr9351) (.nat 2))
def expr18069 : Term Entry := (.div (.add expr9373 expr9373) (.nat 2))
def expr18071 : Term Entry := (.div (.add (.mul (.pow expr7851 2) .one) (.mul .one (.pow expr7851 2))) (.nat 2))
def expr18073 : Term Entry := (.div (.add expr9332 expr9330) (.nat 2))
def expr18075 : Term Entry := (.div (.add expr9291 expr9293) (.nat 2))
def expr18077 : Term Entry := (.div (.add expr9357 expr9355) (.nat 2))
def expr18079 : Term Entry := (.div (.add expr9297 expr9297) (.nat 2))
def expr18093 : Term Entry := (.mul (.atom entry1353) expr9326)
def traceBlocks4512 : List (Term Entry) := [
  expr7466, expr18057,
  expr18059, expr18061,
  expr18063, expr18065,
  expr18067, expr18069,
  expr18071, expr18073,
  expr18075, expr18077,
  expr18079, (.div (.add (.mul expr9326 .one) (.mul .one expr9326)) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry1358)) (.mul (.atom entry1358) expr9326)) (.nat 2)), (.div (.add (.mul expr9326 expr7851) (.mul expr7851 expr9326)) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry1353)) expr18093) (.nat 2)), (.div (.add (.mul expr9326 (.pow expr7851 2)) (.mul (.pow expr7851 2) expr9326)) (.nat 2)),
  (.div (.add (.mul expr9326 expr9326) (.mul expr9326 expr9326)) (.nat 2)), expr7458,
  (.div (.add expr1943 expr1941) (.nat 2)), (.div (.add (.mul (.atom entry416) expr7851) (.mul expr7851 (.atom entry416))) (.nat 2)),
  (.div (.add expr9363 expr9361) (.nat 2)), (.div (.add expr9311 expr9313) (.nat 2))]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows21

/- Erdos1020General/CodeRows22.lean -/
section FileCodeRows22
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr18124 : Term Entry := (.mul expr7851 (.mul expr7851 (.atom entry416)))
def expr18128 : Term Entry := (.mul (.atom entry1353) (.mul expr7851 (.atom entry416)))
def expr18143 : Term Entry := (.mul (.mul expr7851 (.atom entry416)) (.mul expr7851 (.atom entry416)))
def expr18151 : Term Entry := (.mul (.atom entry1353) expr1943)
def expr18169 : Term Entry := (.div (.add (.mul (.atom entry1341) expr7851) (.mul expr7851 (.atom entry1341))) (.nat 2))
def expr18173 : Term Entry := (.div (.add (.mul (.atom entry1341) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1341))) (.nat 2))
def expr18177 : Term Entry := (.div (.add (.mul (.atom entry1341) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1341))) (.nat 2))
def traceBlocks4536 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry416) expr9326) (.mul expr9326 (.atom entry416))) (.nat 2)), expr7460,
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) .one) (.mul .one (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry1358)) (.mul (.atom entry1358) (.mul expr7851 (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr7851) expr18124) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry1353)) expr18128) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr9326) (.mul expr9326 (.mul expr7851 (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry416)) (.mul (.atom entry416) (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add expr18143 expr18143) (.nat 2)),
  expr7512, expr7520,
  (.div (.add (.mul expr1943 expr7851) (.mul expr7851 expr1943)) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry1353)) expr18151) (.nat 2)),
  (.div (.add (.mul expr1943 (.pow expr7851 2)) (.mul (.pow expr7851 2) expr1943)) (.nat 2)), (.div (.add (.mul expr1943 expr9326) (.mul expr9326 expr1943)) (.nat 2)),
  expr7516, (.div (.add (.mul expr1943 (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) expr1943)) (.nat 2)),
  expr7535, expr7468,
  expr7472, expr18169,
  expr18173, expr18177]
def expr18191 : Term Entry := (.div (.add (.mul (.atom entry1354) .one) (.mul .one (.atom entry1354))) (.nat 2))
def expr18195 : Term Entry := (.div (.add (.mul (.atom entry1354) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry1354))) (.nat 2))
def expr18199 : Term Entry := (.div (.add (.mul (.atom entry1354) expr7851) (.mul expr7851 (.atom entry1354))) (.nat 2))
def expr18203 : Term Entry := (.div (.add (.mul (.atom entry1354) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1354))) (.nat 2))
def expr18207 : Term Entry := (.div (.add (.mul (.atom entry1354) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1354))) (.nat 2))
def expr18215 : Term Entry := (.div (.add (.mul (.atom entry1354) (.atom entry416)) (.mul (.atom entry416) (.atom entry1354))) (.nat 2))
def expr18224 : Term Entry := (.mul (.atom entry1354) (.atom entry1341))
def expr18225 : Term Entry := (.mul (.atom entry1341) (.atom entry1354))
def expr18228 : Term Entry := (.mul (.atom entry1354) (.atom entry1354))
def expr18230 : Term Entry := (.div (.add expr18228 expr18228) (.nat 2))
def traceBlocks4560 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry1341) expr9326) (.mul expr9326 (.atom entry1341))) (.nat 2)), expr7470,
  (.div (.add (.mul (.atom entry1341) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry1341))) (.nat 2)), (.div (.add expr7522 expr7521) (.nat 2)),
  expr7474, expr18191,
  expr18195, expr18199,
  expr18203, expr18207,
  (.div (.add (.mul (.atom entry1354) expr9326) (.mul expr9326 (.atom entry1354))) (.nat 2)), expr18215,
  (.div (.add (.mul (.atom entry1354) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry1354))) (.nat 2)), (.div (.add (.mul (.atom entry1354) expr1943) (.mul expr1943 (.atom entry1354))) (.nat 2)),
  (.div (.add expr18224 expr18225) (.nat 2)), expr18230,
  expr7476, expr7480,
  (.div (.add (.mul (.atom entry1342) expr7851) (.mul expr7851 (.atom entry1342))) (.nat 2)), (.div (.add (.mul (.atom entry1342) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1342))) (.nat 2)),
  (.div (.add (.mul (.atom entry1342) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1342))) (.nat 2)), (.div (.add (.mul (.atom entry1342) expr9326) (.mul expr9326 (.atom entry1342))) (.nat 2)),
  expr7478, (.div (.add (.mul (.atom entry1342) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry1342))) (.nat 2))]
def expr18305 : Term Entry := (.mul (.atom entry1355) (.atom entry1355))
def traceBlocks4584 : List (Term Entry) := [
  (.div (.add expr7526 expr7525) (.nat 2)), expr7482,
  (.div (.add (.mul (.atom entry1342) (.atom entry1354)) (.mul (.atom entry1354) (.atom entry1342))) (.nat 2)), expr7484,
  (.div (.add (.mul (.atom entry1355) .one) (.mul .one (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry1355))) (.nat 2)),
  (.div (.add (.mul (.atom entry1355) expr7851) (.mul expr7851 (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1355))) (.nat 2)),
  (.div (.add (.mul (.atom entry1355) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) expr9326) (.mul expr9326 (.atom entry1355))) (.nat 2)),
  (.div (.add (.mul (.atom entry1355) (.atom entry416)) (.mul (.atom entry416) (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry1355))) (.nat 2)),
  (.div (.add (.mul (.atom entry1355) expr1943) (.mul expr1943 (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) (.atom entry1341)) (.mul (.atom entry1341) (.atom entry1355))) (.nat 2)),
  (.div (.add (.mul (.atom entry1355) (.atom entry1354)) (.mul (.atom entry1354) (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry1355))) (.nat 2)),
  (.div (.add expr18305 expr18305) (.nat 2)), expr7489,
  expr7497, (.div (.add (.mul (.pow (.atom entry416) 2) expr7851) (.mul expr7851 (.pow (.atom entry416) 2))) (.nat 2)),
  (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1353)) (.mul (.atom entry1353) (.pow (.atom entry416) 2))) (.nat 2)), (.div (.add (.mul (.pow (.atom entry416) 2) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.pow (.atom entry416) 2))) (.nat 2)),
  (.div (.add (.mul (.pow (.atom entry416) 2) expr9326) (.mul expr9326 (.pow (.atom entry416) 2))) (.nat 2)), expr7493]
def expr18367 : Term Entry := (.div (.add (.mul (.atom entry1360) .one) (.mul .one (.atom entry1360))) (.nat 2))
def expr18369 : Term Entry := (.div (.add expr9401 expr9403) (.nat 2))
def traceBlocks4608 : List (Term Entry) := [
  (.div (.add (.mul (.pow (.atom entry416) 2) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.pow (.atom entry416) 2))) (.nat 2)), (.div (.add expr7530 expr7529) (.nat 2)),
  expr7501, (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1354)) (.mul (.atom entry1354) (.pow (.atom entry416) 2))) (.nat 2)),
  expr7505, (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1355)) (.mul (.atom entry1355) (.pow (.atom entry416) 2))) (.nat 2)),
  expr7508, expr7540,
  expr7548, (.div (.add (.mul (.pow (.atom entry1358) 2) expr7851) (.mul expr7851 (.pow (.atom entry1358) 2))) (.nat 2)),
  (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1353)) (.mul (.atom entry1353) (.pow (.atom entry1358) 2))) (.nat 2)), (.div (.add (.mul (.pow (.atom entry1358) 2) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.pow (.atom entry1358) 2))) (.nat 2)),
  (.div (.add (.mul (.pow (.atom entry1358) 2) expr9326) (.mul expr9326 (.pow (.atom entry1358) 2))) (.nat 2)), expr7544,
  (.div (.add (.mul (.pow (.atom entry1358) 2) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.pow (.atom entry1358) 2))) (.nat 2)), expr7564,
  expr7552, (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1354)) (.mul (.atom entry1354) (.pow (.atom entry1358) 2))) (.nat 2)),
  expr7556, (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1355)) (.mul (.atom entry1355) (.pow (.atom entry1358) 2))) (.nat 2)),
  expr7560, expr7567,
  expr18367, expr18369]
def expr18371 : Term Entry := (.div (.add expr9383 expr9385) (.nat 2))
def expr18373 : Term Entry := (.div (.add expr9407 expr9409) (.nat 2))
def expr18375 : Term Entry := (.div (.add expr9389 expr9391) (.nat 2))
def expr18376 : Term Entry := (.mul (.atom entry1360) expr9326)
def expr18381 : Term Entry := (.div (.add expr9395 expr9397) (.nat 2))
def expr18382 : Term Entry := (.mul (.atom entry1360) (.mul expr7851 (.atom entry416)))
def expr18386 : Term Entry := (.mul (.atom entry1360) expr1943)
def expr18390 : Term Entry := (.mul (.atom entry1360) (.atom entry1341))
def expr18391 : Term Entry := (.mul (.atom entry1341) (.atom entry1360))
def expr18394 : Term Entry := (.mul (.atom entry1360) (.atom entry1354))
def expr18395 : Term Entry := (.mul (.atom entry1354) (.atom entry1360))
def expr18415 : Term Entry := (.div (.add expr9413 expr9413) (.nat 2))
def expr18417 : Term Entry := (.div (.add (.mul (.atom entry1361) .one) (.mul .one (.atom entry1361))) (.nat 2))
def expr18419 : Term Entry := (.div (.add expr9441 expr9443) (.nat 2))
def expr18421 : Term Entry := (.div (.add expr9423 expr9425) (.nat 2))
def expr18423 : Term Entry := (.div (.add expr9447 expr9449) (.nat 2))
def expr18425 : Term Entry := (.div (.add expr9429 expr9431) (.nat 2))
def expr18426 : Term Entry := (.mul (.atom entry1361) expr9326)
def expr18431 : Term Entry := (.div (.add expr9435 expr9437) (.nat 2))
def expr18432 : Term Entry := (.mul (.atom entry1361) (.mul expr7851 (.atom entry416)))
def expr18436 : Term Entry := (.mul (.atom entry1361) expr1943)
def expr18440 : Term Entry := (.mul (.atom entry1361) (.atom entry1341))
def expr18441 : Term Entry := (.mul (.atom entry1341) (.atom entry1361))
def traceBlocks4632 : List (Term Entry) := [
  expr18371, expr18373,
  expr18375, (.div (.add expr18376 (.mul expr9326 (.atom entry1360))) (.nat 2)),
  expr18381, (.div (.add expr18382 (.mul (.mul expr7851 (.atom entry416)) (.atom entry1360))) (.nat 2)),
  (.div (.add expr18386 (.mul expr1943 (.atom entry1360))) (.nat 2)), (.div (.add expr18390 expr18391) (.nat 2)),
  (.div (.add expr18394 expr18395) (.nat 2)), (.div (.add (.mul (.atom entry1360) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry1360))) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) (.atom entry1355)) (.mul (.atom entry1355) (.atom entry1360))) (.nat 2)), (.div (.add (.mul (.atom entry1360) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry1360))) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry1360))) (.nat 2)), expr18415,
  expr18417, expr18419,
  expr18421, expr18423,
  expr18425, (.div (.add expr18426 (.mul expr9326 (.atom entry1361))) (.nat 2)),
  expr18431, (.div (.add expr18432 (.mul (.mul expr7851 (.atom entry416)) (.atom entry1361))) (.nat 2)),
  (.div (.add expr18436 (.mul expr1943 (.atom entry1361))) (.nat 2)), (.div (.add expr18440 expr18441) (.nat 2))]
def expr18444 : Term Entry := (.mul (.atom entry1361) (.atom entry1354))
def expr18445 : Term Entry := (.mul (.atom entry1354) (.atom entry1361))
def expr18465 : Term Entry := (.div (.add expr9453 expr9455) (.nat 2))
def expr18467 : Term Entry := (.div (.add expr9459 expr9459) (.nat 2))
def traceBlocks4656 : List (Term Entry) := [
  (.div (.add expr18444 expr18445) (.nat 2)), (.div (.add (.mul (.atom entry1361) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry1361))) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) (.atom entry1355)) (.mul (.atom entry1355) (.atom entry1361))) (.nat 2)), (.div (.add (.mul (.atom entry1361) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry1361))) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry1361))) (.nat 2)), expr18465,
  expr18467, expr7456,
  expr7458, expr7460,
  expr7462, expr7464,
  expr7466, expr18057,
  (.div (.add (.mul expr7851 (.atom entry416)) (.mul (.atom entry416) expr7851)) (.nat 2)), expr18059,
  expr18061, expr18063,
  (.div (.add expr9361 expr9363) (.nat 2)), expr18065,
  expr18067, expr18069,
  expr18071, (.div (.add expr9313 expr9311) (.nat 2))]
def expr18505 : Term Entry := (.mul (.atom entry1359) (.atom entry416))
def expr18506 : Term Entry := (.mul (.atom entry416) (.atom entry1359))
def expr18509 : Term Entry := (.mul (.atom entry1359) (.atom entry1358))
def expr18510 : Term Entry := (.mul (.atom entry1358) (.atom entry1359))
def expr18513 : Term Entry := (.mul (.atom entry1359) expr7851)
def expr18514 : Term Entry := (.mul expr7851 (.atom entry1359))
def expr18529 : Term Entry := (.mul (.atom entry1359) (.atom entry1359))
def traceBlocks4680 : List (Term Entry) := [
  expr18073, expr18075,
  expr18077, expr18079,
  (.div (.add (.mul expr7891 .one) (.mul .one expr7891)) (.nat 2)), (.div (.add (.mul expr7891 (.atom entry416)) (.mul (.atom entry416) expr7891)) (.nat 2)),
  (.div (.add (.mul expr7891 (.atom entry1358)) (.mul (.atom entry1358) expr7891)) (.nat 2)), (.div (.add (.mul expr7891 expr7851) (.mul expr7851 expr7891)) (.nat 2)),
  (.div (.add (.mul expr7891 (.atom entry1353)) (.mul (.atom entry1353) expr7891)) (.nat 2)), (.div (.add (.mul expr7891 (.pow expr7851 2)) (.mul (.pow expr7851 2) expr7891)) (.nat 2)),
  (.div (.add (.mul expr7891 expr7891) (.mul expr7891 expr7891)) (.nat 2)), (.div (.add (.mul (.atom entry1359) .one) (.mul .one (.atom entry1359))) (.nat 2)),
  (.div (.add expr18505 expr18506) (.nat 2)), (.div (.add expr18509 expr18510) (.nat 2)),
  (.div (.add expr18513 expr18514) (.nat 2)), (.div (.add (.mul (.atom entry1359) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1359))) (.nat 2)),
  (.div (.add (.mul (.atom entry1359) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1359))) (.nat 2)), (.div (.add (.mul (.atom entry1359) expr7891) (.mul expr7891 (.atom entry1359))) (.nat 2)),
  (.div (.add expr18529 expr18529) (.nat 2)), expr18367,
  expr18381, expr18369,
  expr18371, expr18373]
def expr18536 : Term Entry := (.mul (.atom entry1360) (.atom entry1359))
def expr18537 : Term Entry := (.mul (.atom entry1359) (.atom entry1360))
def expr18544 : Term Entry := (.mul (.atom entry1361) (.atom entry1359))
def expr18545 : Term Entry := (.mul (.atom entry1359) (.atom entry1361))
def traceBlocks4704 : List (Term Entry) := [
  expr18375, (.div (.add (.mul (.atom entry1360) expr7891) (.mul expr7891 (.atom entry1360))) (.nat 2)),
  (.div (.add expr18536 expr18537) (.nat 2)), expr18415,
  expr18417, expr18431,
  expr18419, expr18421,
  expr18423, expr18425,
  (.div (.add (.mul (.atom entry1361) expr7891) (.mul expr7891 (.atom entry1361))) (.nat 2)), (.div (.add expr18544 expr18545) (.nat 2)),
  expr18465, expr18467,
  (.div (.add (.mul expr7929 .one) (.mul .one expr7929)) (.nat 2)), (.div (.add (.mul expr7929 (.atom entry416)) (.mul (.atom entry416) expr7929)) (.nat 2)),
  (.div (.add (.mul expr7929 (.atom entry1358)) (.mul (.atom entry1358) expr7929)) (.nat 2)), (.div (.add (.mul expr7929 expr7851) (.mul expr7851 expr7929)) (.nat 2)),
  (.div (.add (.mul expr7929 (.atom entry1353)) (.mul (.atom entry1353) expr7929)) (.nat 2)), (.div (.add (.mul expr7929 (.pow expr7851 2)) (.mul (.pow expr7851 2) expr7929)) (.nat 2)),
  (.div (.add (.mul expr7929 expr7891) (.mul expr7891 expr7929)) (.nat 2)), (.div (.add (.mul expr7929 (.atom entry1359)) (.mul (.atom entry1359) expr7929)) (.nat 2)),
  (.div (.add (.mul expr7929 (.atom entry1360)) (.mul (.atom entry1360) expr7929)) (.nat 2)), (.div (.add (.mul expr7929 (.atom entry1361)) (.mul (.atom entry1361) expr7929)) (.nat 2))]
def expr18635 : Term Entry := (.mul (.atom entry1348) (.atom entry1348))
def traceBlocks4728 : List (Term Entry) := [
  (.div (.add (.mul expr7929 expr7929) (.mul expr7929 expr7929)) (.nat 2)), (.div (.add (.mul (.atom entry1348) .one) (.mul .one (.atom entry1348))) (.nat 2)),
  (.div (.add (.mul (.atom entry1348) (.atom entry416)) (.mul (.atom entry416) (.atom entry1348))) (.nat 2)), (.div (.add (.mul (.atom entry1348) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry1348))) (.nat 2)),
  (.div (.add (.mul (.atom entry1348) expr7851) (.mul expr7851 (.atom entry1348))) (.nat 2)), (.div (.add (.mul (.atom entry1348) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1348))) (.nat 2)),
  (.div (.add (.mul (.atom entry1348) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1348))) (.nat 2)), (.div (.add (.mul (.atom entry1348) expr7891) (.mul expr7891 (.atom entry1348))) (.nat 2)),
  (.div (.add (.mul (.atom entry1348) (.atom entry1359)) (.mul (.atom entry1359) (.atom entry1348))) (.nat 2)), (.div (.add (.mul (.atom entry1348) (.atom entry1360)) (.mul (.atom entry1360) (.atom entry1348))) (.nat 2)),
  (.div (.add (.mul (.atom entry1348) (.atom entry1361)) (.mul (.atom entry1361) (.atom entry1348))) (.nat 2)), (.div (.add (.mul (.atom entry1348) expr7929) (.mul expr7929 (.atom entry1348))) (.nat 2)),
  (.div (.add expr18635 expr18635) (.nat 2)), expr18191,
  expr18215, expr18195,
  expr18199, expr18203,
  expr18207, (.div (.add (.mul (.atom entry1354) expr7891) (.mul expr7891 (.atom entry1354))) (.nat 2)),
  (.div (.add (.mul (.atom entry1354) (.atom entry1359)) (.mul (.atom entry1359) (.atom entry1354))) (.nat 2)), (.div (.add expr18395 expr18394) (.nat 2)),
  (.div (.add expr18445 expr18444) (.nat 2)), (.div (.add (.mul (.atom entry1354) expr7929) (.mul expr7929 (.atom entry1354))) (.nat 2))]
def expr18687 : Term Entry := (.mul expr7851 (.mul expr7851 expr7851))
def traceBlocks4752 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry1354) (.atom entry1348)) (.mul (.atom entry1348) (.atom entry1354))) (.nat 2)), expr18230,
  expr7468, expr7470,
  expr7472, expr18169,
  expr18173, expr18177,
  (.div (.add (.mul (.atom entry1341) expr7891) (.mul expr7891 (.atom entry1341))) (.nat 2)), (.div (.add (.mul (.atom entry1341) (.atom entry1359)) (.mul (.atom entry1359) (.atom entry1341))) (.nat 2)),
  (.div (.add expr18391 expr18390) (.nat 2)), (.div (.add expr18441 expr18440) (.nat 2)),
  (.div (.add (.mul (.atom entry1341) expr7929) (.mul expr7929 (.atom entry1341))) (.nat 2)), (.div (.add (.mul (.atom entry1341) (.atom entry1348)) (.mul (.atom entry1348) (.atom entry1341))) (.nat 2)),
  (.div (.add expr18225 expr18224) (.nat 2)), expr7474,
  (.div (.add (.mul expr7851 (.mul .one .one)) (.mul expr7851 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7851 (.mul expr7851 .one)) (.mul expr7851 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr18687 expr18687) (.nat 2)), (.div (.add (.mul expr7851 (.mul (.atom entry1358) .one)) (.mul expr7851 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7851 expr9324) (.mul expr7851 expr9326)) (.nat 2)), (.div (.add (.mul expr7851 expr1947) (.mul expr7851 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7851 (.mul (.atom entry1359) .one)) (.mul expr7851 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7851 expr18513) (.mul expr7851 expr18514)) (.nat 2))]
def expr18789 : Term Entry := (.mul expr7871 (.mul expr7851 expr7851))
def traceBlocks4776 : List (Term Entry) := [
  (.div (.add (.mul expr7851 expr18509) (.mul expr7851 expr18510)) (.nat 2)), (.div (.add (.mul expr7851 expr18529) (.mul expr7851 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7851 (.mul (.atom entry1360) .one)) (.mul expr7851 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7851 expr9383) (.mul expr7851 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7851 expr9401) (.mul expr7851 expr9403)) (.nat 2)), (.div (.add (.mul expr7851 expr18536) (.mul expr7851 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7851 expr9413) (.mul expr7851 expr9413)) (.nat 2)), (.div (.add (.mul expr7851 (.mul (.atom entry1361) .one)) (.mul expr7851 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7851 expr9423) (.mul expr7851 expr9425)) (.nat 2)), (.div (.add (.mul expr7851 expr9441) (.mul expr7851 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7851 expr18544) (.mul expr7851 expr18545)) (.nat 2)), (.div (.add (.mul expr7851 expr9453) (.mul expr7851 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7851 expr9459) (.mul expr7851 expr9459)) (.nat 2)), (.div (.add (.mul expr7851 (.mul (.atom entry416) .one)) (.mul expr7851 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7851 (.mul (.atom entry416) expr7851)) expr18124) (.nat 2)), (.div (.add (.mul expr7851 expr1943) (.mul expr7851 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7851 expr18506) (.mul expr7851 expr18505)) (.nat 2)), (.div (.add (.mul expr7851 expr9397) (.mul expr7851 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7851 expr9437) (.mul expr7851 expr9435)) (.nat 2)), (.div (.add (.mul expr7851 expr1899) (.mul expr7851 expr1899)) (.nat 2)),
  (.div (.add (.mul expr7871 (.mul .one .one)) (.mul expr7871 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7871 (.mul expr7851 .one)) (.mul expr7871 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr18789 expr18789) (.nat 2)), (.div (.add (.mul expr7871 (.mul (.atom entry1358) .one)) (.mul expr7871 (.mul .one (.atom entry1358)))) (.nat 2))]
def traceBlocks4800 : List (Term Entry) := [
  (.div (.add (.mul expr7871 expr9324) (.mul expr7871 expr9326)) (.nat 2)), (.div (.add (.mul expr7871 expr1947) (.mul expr7871 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7871 (.mul (.atom entry1359) .one)) (.mul expr7871 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7871 expr18513) (.mul expr7871 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7871 expr18509) (.mul expr7871 expr18510)) (.nat 2)), (.div (.add (.mul expr7871 expr18529) (.mul expr7871 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7871 (.mul (.atom entry1360) .one)) (.mul expr7871 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7871 expr9383) (.mul expr7871 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7871 expr9401) (.mul expr7871 expr9403)) (.nat 2)), (.div (.add (.mul expr7871 expr18536) (.mul expr7871 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7871 expr9413) (.mul expr7871 expr9413)) (.nat 2)), (.div (.add (.mul expr7871 (.mul (.atom entry1361) .one)) (.mul expr7871 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7871 expr9423) (.mul expr7871 expr9425)) (.nat 2)), (.div (.add (.mul expr7871 expr9441) (.mul expr7871 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7871 expr18544) (.mul expr7871 expr18545)) (.nat 2)), (.div (.add (.mul expr7871 expr9453) (.mul expr7871 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7871 expr9459) (.mul expr7871 expr9459)) (.nat 2)), (.div (.add (.mul expr7871 (.mul (.atom entry416) .one)) (.mul expr7871 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7871 (.mul (.atom entry416) expr7851)) (.mul expr7871 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7871 expr1943) (.mul expr7871 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7871 expr18506) (.mul expr7871 expr18505)) (.nat 2)), (.div (.add (.mul expr7871 expr9397) (.mul expr7871 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7871 expr9437) (.mul expr7871 expr9435)) (.nat 2)), (.div (.add (.mul expr7871 expr1899) (.mul expr7871 expr1899)) (.nat 2))]
def expr18894 : Term Entry := (.mul expr7861 (.mul expr7851 expr7851))
def traceBlocks4824 : List (Term Entry) := [
  (.div (.add (.mul expr7861 (.mul .one .one)) (.mul expr7861 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7861 (.mul expr7851 .one)) (.mul expr7861 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr18894 expr18894) (.nat 2)), (.div (.add (.mul expr7861 (.mul (.atom entry1358) .one)) (.mul expr7861 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7861 expr9324) (.mul expr7861 expr9326)) (.nat 2)), (.div (.add (.mul expr7861 expr1947) (.mul expr7861 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7861 (.mul (.atom entry1359) .one)) (.mul expr7861 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7861 expr18513) (.mul expr7861 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7861 expr18509) (.mul expr7861 expr18510)) (.nat 2)), (.div (.add (.mul expr7861 expr18529) (.mul expr7861 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7861 (.mul (.atom entry1360) .one)) (.mul expr7861 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7861 expr9383) (.mul expr7861 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7861 expr9401) (.mul expr7861 expr9403)) (.nat 2)), (.div (.add (.mul expr7861 expr18536) (.mul expr7861 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7861 expr9413) (.mul expr7861 expr9413)) (.nat 2)), (.div (.add (.mul expr7861 (.mul (.atom entry1361) .one)) (.mul expr7861 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7861 expr9423) (.mul expr7861 expr9425)) (.nat 2)), (.div (.add (.mul expr7861 expr9441) (.mul expr7861 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7861 expr18544) (.mul expr7861 expr18545)) (.nat 2)), (.div (.add (.mul expr7861 expr9453) (.mul expr7861 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7861 expr9459) (.mul expr7861 expr9459)) (.nat 2)), (.div (.add (.mul expr7861 (.mul (.atom entry416) .one)) (.mul expr7861 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7861 (.mul (.atom entry416) expr7851)) (.mul expr7861 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7861 expr1943) (.mul expr7861 expr1941)) (.nat 2))]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows22

/- Erdos1020General/CodeRows23.lean -/
section FileCodeRows23
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr18999 : Term Entry := (.mul expr7878 (.mul expr7851 expr7851))
def traceBlocks4848 : List (Term Entry) := [
  (.div (.add (.mul expr7861 expr18506) (.mul expr7861 expr18505)) (.nat 2)), (.div (.add (.mul expr7861 expr9397) (.mul expr7861 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7861 expr9437) (.mul expr7861 expr9435)) (.nat 2)), (.div (.add (.mul expr7861 expr1899) (.mul expr7861 expr1899)) (.nat 2)),
  (.div (.add (.mul expr7878 (.mul .one .one)) (.mul expr7878 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7878 (.mul expr7851 .one)) (.mul expr7878 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr18999 expr18999) (.nat 2)), (.div (.add (.mul expr7878 (.mul (.atom entry1358) .one)) (.mul expr7878 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7878 expr9324) (.mul expr7878 expr9326)) (.nat 2)), (.div (.add (.mul expr7878 expr1947) (.mul expr7878 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7878 (.mul (.atom entry1359) .one)) (.mul expr7878 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7878 expr18513) (.mul expr7878 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7878 expr18509) (.mul expr7878 expr18510)) (.nat 2)), (.div (.add (.mul expr7878 expr18529) (.mul expr7878 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7878 (.mul (.atom entry1360) .one)) (.mul expr7878 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7878 expr9383) (.mul expr7878 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7878 expr9401) (.mul expr7878 expr9403)) (.nat 2)), (.div (.add (.mul expr7878 expr18536) (.mul expr7878 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7878 expr9413) (.mul expr7878 expr9413)) (.nat 2)), (.div (.add (.mul expr7878 (.mul (.atom entry1361) .one)) (.mul expr7878 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7878 expr9423) (.mul expr7878 expr9425)) (.nat 2)), (.div (.add (.mul expr7878 expr9441) (.mul expr7878 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7878 expr18544) (.mul expr7878 expr18545)) (.nat 2)), (.div (.add (.mul expr7878 expr9453) (.mul expr7878 expr9455)) (.nat 2))]
def expr19104 : Term Entry := (.mul expr7855 (.mul expr7851 expr7851))
def traceBlocks4872 : List (Term Entry) := [
  (.div (.add (.mul expr7878 expr9459) (.mul expr7878 expr9459)) (.nat 2)), (.div (.add (.mul expr7878 (.mul (.atom entry416) .one)) (.mul expr7878 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7878 (.mul (.atom entry416) expr7851)) (.mul expr7878 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7878 expr1943) (.mul expr7878 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7878 expr18506) (.mul expr7878 expr18505)) (.nat 2)), (.div (.add (.mul expr7878 expr9397) (.mul expr7878 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7878 expr9437) (.mul expr7878 expr9435)) (.nat 2)), (.div (.add (.mul expr7878 expr1899) (.mul expr7878 expr1899)) (.nat 2)),
  (.div (.add (.mul expr7855 (.mul .one .one)) (.mul expr7855 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7855 (.mul expr7851 .one)) (.mul expr7855 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr19104 expr19104) (.nat 2)), (.div (.add (.mul expr7855 (.mul (.atom entry1358) .one)) (.mul expr7855 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7855 expr9324) (.mul expr7855 expr9326)) (.nat 2)), (.div (.add (.mul expr7855 expr1947) (.mul expr7855 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7855 (.mul (.atom entry1359) .one)) (.mul expr7855 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7855 expr18513) (.mul expr7855 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7855 expr18509) (.mul expr7855 expr18510)) (.nat 2)), (.div (.add (.mul expr7855 expr18529) (.mul expr7855 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7855 (.mul (.atom entry1360) .one)) (.mul expr7855 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7855 expr9383) (.mul expr7855 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7855 expr9401) (.mul expr7855 expr9403)) (.nat 2)), (.div (.add (.mul expr7855 expr18536) (.mul expr7855 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7855 expr9413) (.mul expr7855 expr9413)) (.nat 2)), (.div (.add (.mul expr7855 (.mul (.atom entry1361) .one)) (.mul expr7855 (.mul .one (.atom entry1361)))) (.nat 2))]
def expr19209 : Term Entry := (.mul expr8214 (.mul expr7851 expr7851))
def traceBlocks4896 : List (Term Entry) := [
  (.div (.add (.mul expr7855 expr9423) (.mul expr7855 expr9425)) (.nat 2)), (.div (.add (.mul expr7855 expr9441) (.mul expr7855 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7855 expr18544) (.mul expr7855 expr18545)) (.nat 2)), (.div (.add (.mul expr7855 expr9453) (.mul expr7855 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7855 expr9459) (.mul expr7855 expr9459)) (.nat 2)), (.div (.add (.mul expr7855 (.mul (.atom entry416) .one)) (.mul expr7855 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7855 (.mul (.atom entry416) expr7851)) (.mul expr7855 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7855 expr1943) (.mul expr7855 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7855 expr18506) (.mul expr7855 expr18505)) (.nat 2)), (.div (.add (.mul expr7855 expr9397) (.mul expr7855 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7855 expr9437) (.mul expr7855 expr9435)) (.nat 2)), (.div (.add (.mul expr7855 expr1899) (.mul expr7855 expr1899)) (.nat 2)),
  (.div (.add (.mul expr8214 (.mul .one .one)) (.mul expr8214 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr8214 (.mul expr7851 .one)) (.mul expr8214 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr19209 expr19209) (.nat 2)), (.div (.add (.mul expr8214 (.mul (.atom entry1358) .one)) (.mul expr8214 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr8214 expr9324) (.mul expr8214 expr9326)) (.nat 2)), (.div (.add (.mul expr8214 expr1947) (.mul expr8214 expr1947)) (.nat 2)),
  (.div (.add (.mul expr8214 (.mul (.atom entry1359) .one)) (.mul expr8214 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr8214 expr18513) (.mul expr8214 expr18514)) (.nat 2)),
  (.div (.add (.mul expr8214 expr18509) (.mul expr8214 expr18510)) (.nat 2)), (.div (.add (.mul expr8214 expr18529) (.mul expr8214 expr18529)) (.nat 2)),
  (.div (.add (.mul expr8214 (.mul (.atom entry1360) .one)) (.mul expr8214 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr8214 expr9383) (.mul expr8214 expr9385)) (.nat 2))]
def expr19314 : Term Entry := (.mul expr7891 (.mul expr7851 expr7851))
def traceBlocks4920 : List (Term Entry) := [
  (.div (.add (.mul expr8214 expr9401) (.mul expr8214 expr9403)) (.nat 2)), (.div (.add (.mul expr8214 expr18536) (.mul expr8214 expr18537)) (.nat 2)),
  (.div (.add (.mul expr8214 expr9413) (.mul expr8214 expr9413)) (.nat 2)), (.div (.add (.mul expr8214 (.mul (.atom entry1361) .one)) (.mul expr8214 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr8214 expr9423) (.mul expr8214 expr9425)) (.nat 2)), (.div (.add (.mul expr8214 expr9441) (.mul expr8214 expr9443)) (.nat 2)),
  (.div (.add (.mul expr8214 expr18544) (.mul expr8214 expr18545)) (.nat 2)), (.div (.add (.mul expr8214 expr9453) (.mul expr8214 expr9455)) (.nat 2)),
  (.div (.add (.mul expr8214 expr9459) (.mul expr8214 expr9459)) (.nat 2)), (.div (.add (.mul expr8214 (.mul (.atom entry416) .one)) (.mul expr8214 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr8214 (.mul (.atom entry416) expr7851)) (.mul expr8214 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr8214 expr1943) (.mul expr8214 expr1941)) (.nat 2)),
  (.div (.add (.mul expr8214 expr18506) (.mul expr8214 expr18505)) (.nat 2)), (.div (.add (.mul expr8214 expr9397) (.mul expr8214 expr9395)) (.nat 2)),
  (.div (.add (.mul expr8214 expr9437) (.mul expr8214 expr9435)) (.nat 2)), (.div (.add (.mul expr8214 expr1899) (.mul expr8214 expr1899)) (.nat 2)),
  (.div (.add (.mul expr7891 (.mul .one .one)) (.mul expr7891 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7891 (.mul expr7851 .one)) (.mul expr7891 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr19314 expr19314) (.nat 2)), (.div (.add (.mul expr7891 (.mul (.atom entry1358) .one)) (.mul expr7891 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7891 expr9324) (.mul expr7891 expr9326)) (.nat 2)), (.div (.add (.mul expr7891 expr1947) (.mul expr7891 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7891 (.mul (.atom entry1359) .one)) (.mul expr7891 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7891 expr18513) (.mul expr7891 expr18514)) (.nat 2))]
def expr19419 : Term Entry := (.mul expr7902 (.mul expr7851 expr7851))
def traceBlocks4944 : List (Term Entry) := [
  (.div (.add (.mul expr7891 expr18509) (.mul expr7891 expr18510)) (.nat 2)), (.div (.add (.mul expr7891 expr18529) (.mul expr7891 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7891 (.mul (.atom entry1360) .one)) (.mul expr7891 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7891 expr9383) (.mul expr7891 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7891 expr9401) (.mul expr7891 expr9403)) (.nat 2)), (.div (.add (.mul expr7891 expr18536) (.mul expr7891 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7891 expr9413) (.mul expr7891 expr9413)) (.nat 2)), (.div (.add (.mul expr7891 (.mul (.atom entry1361) .one)) (.mul expr7891 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7891 expr9423) (.mul expr7891 expr9425)) (.nat 2)), (.div (.add (.mul expr7891 expr9441) (.mul expr7891 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7891 expr18544) (.mul expr7891 expr18545)) (.nat 2)), (.div (.add (.mul expr7891 expr9453) (.mul expr7891 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7891 expr9459) (.mul expr7891 expr9459)) (.nat 2)), (.div (.add (.mul expr7891 (.mul (.atom entry416) .one)) (.mul expr7891 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7891 (.mul (.atom entry416) expr7851)) (.mul expr7891 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7891 expr1943) (.mul expr7891 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7891 expr18506) (.mul expr7891 expr18505)) (.nat 2)), (.div (.add (.mul expr7891 expr9397) (.mul expr7891 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7891 expr9437) (.mul expr7891 expr9435)) (.nat 2)), (.div (.add (.mul expr7891 expr1899) (.mul expr7891 expr1899)) (.nat 2)),
  (.div (.add (.mul expr7902 (.mul .one .one)) (.mul expr7902 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7902 (.mul expr7851 .one)) (.mul expr7902 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr19419 expr19419) (.nat 2)), (.div (.add (.mul expr7902 (.mul (.atom entry1358) .one)) (.mul expr7902 (.mul .one (.atom entry1358)))) (.nat 2))]
def traceBlocks4968 : List (Term Entry) := [
  (.div (.add (.mul expr7902 expr9324) (.mul expr7902 expr9326)) (.nat 2)), (.div (.add (.mul expr7902 expr1947) (.mul expr7902 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7902 (.mul (.atom entry1359) .one)) (.mul expr7902 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7902 expr18513) (.mul expr7902 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7902 expr18509) (.mul expr7902 expr18510)) (.nat 2)), (.div (.add (.mul expr7902 expr18529) (.mul expr7902 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7902 (.mul (.atom entry1360) .one)) (.mul expr7902 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7902 expr9383) (.mul expr7902 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7902 expr9401) (.mul expr7902 expr9403)) (.nat 2)), (.div (.add (.mul expr7902 expr18536) (.mul expr7902 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7902 expr9413) (.mul expr7902 expr9413)) (.nat 2)), (.div (.add (.mul expr7902 (.mul (.atom entry1361) .one)) (.mul expr7902 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7902 expr9423) (.mul expr7902 expr9425)) (.nat 2)), (.div (.add (.mul expr7902 expr9441) (.mul expr7902 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7902 expr18544) (.mul expr7902 expr18545)) (.nat 2)), (.div (.add (.mul expr7902 expr9453) (.mul expr7902 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7902 expr9459) (.mul expr7902 expr9459)) (.nat 2)), (.div (.add (.mul expr7902 (.mul (.atom entry416) .one)) (.mul expr7902 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7902 (.mul (.atom entry416) expr7851)) (.mul expr7902 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7902 expr1943) (.mul expr7902 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7902 expr18506) (.mul expr7902 expr18505)) (.nat 2)), (.div (.add (.mul expr7902 expr9397) (.mul expr7902 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7902 expr9437) (.mul expr7902 expr9435)) (.nat 2)), (.div (.add (.mul expr7902 expr1899) (.mul expr7902 expr1899)) (.nat 2))]
def expr19517 : Term Entry := (.sub expr7896 (.pow expr7851 2))
def expr19518 : Term Entry := (.mul expr19517 (.mul .one .one))
def expr19525 : Term Entry := (.mul expr19517 (.mul expr7851 expr7851))
def traceBlocks4992 : List (Term Entry) := [
  (.div (.add expr19518 expr19518) (.nat 2)), (.div (.add (.mul expr19517 (.mul expr7851 .one)) (.mul expr19517 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr19525 expr19525) (.nat 2)), (.div (.add (.mul expr19517 (.mul (.atom entry1358) .one)) (.mul expr19517 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr19517 expr9324) (.mul expr19517 expr9326)) (.nat 2)), (.div (.add (.mul expr19517 expr1947) (.mul expr19517 expr1947)) (.nat 2)),
  (.div (.add (.mul expr19517 (.mul (.atom entry1359) .one)) (.mul expr19517 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr19517 expr18513) (.mul expr19517 expr18514)) (.nat 2)),
  (.div (.add (.mul expr19517 expr18509) (.mul expr19517 expr18510)) (.nat 2)), (.div (.add (.mul expr19517 expr18529) (.mul expr19517 expr18529)) (.nat 2)),
  (.div (.add (.mul expr19517 (.mul (.atom entry1360) .one)) (.mul expr19517 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr19517 expr9383) (.mul expr19517 expr9385)) (.nat 2)),
  (.div (.add (.mul expr19517 expr9401) (.mul expr19517 expr9403)) (.nat 2)), (.div (.add (.mul expr19517 expr18536) (.mul expr19517 expr18537)) (.nat 2)),
  (.div (.add (.mul expr19517 expr9413) (.mul expr19517 expr9413)) (.nat 2)), (.div (.add (.mul expr19517 (.mul (.atom entry1361) .one)) (.mul expr19517 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr19517 expr9423) (.mul expr19517 expr9425)) (.nat 2)), (.div (.add (.mul expr19517 expr9441) (.mul expr19517 expr9443)) (.nat 2)),
  (.div (.add (.mul expr19517 expr18544) (.mul expr19517 expr18545)) (.nat 2)), (.div (.add (.mul expr19517 expr9453) (.mul expr19517 expr9455)) (.nat 2)),
  (.div (.add (.mul expr19517 expr9459) (.mul expr19517 expr9459)) (.nat 2)), (.div (.add (.mul expr19517 (.mul (.atom entry416) .one)) (.mul expr19517 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr19517 (.mul (.atom entry416) expr7851)) (.mul expr19517 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr19517 expr1943) (.mul expr19517 expr1941)) (.nat 2))]
def expr19630 : Term Entry := (.mul expr7933 (.mul expr7851 expr7851))
def traceBlocks5016 : List (Term Entry) := [
  (.div (.add (.mul expr19517 expr18506) (.mul expr19517 expr18505)) (.nat 2)), (.div (.add (.mul expr19517 expr9397) (.mul expr19517 expr9395)) (.nat 2)),
  (.div (.add (.mul expr19517 expr9437) (.mul expr19517 expr9435)) (.nat 2)), (.div (.add (.mul expr19517 expr1899) (.mul expr19517 expr1899)) (.nat 2)),
  (.div (.add (.mul expr7933 (.mul .one .one)) (.mul expr7933 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7933 (.mul expr7851 .one)) (.mul expr7933 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr19630 expr19630) (.nat 2)), (.div (.add (.mul expr7933 (.mul (.atom entry1358) .one)) (.mul expr7933 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7933 expr9324) (.mul expr7933 expr9326)) (.nat 2)), (.div (.add (.mul expr7933 expr1947) (.mul expr7933 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7933 (.mul (.atom entry1359) .one)) (.mul expr7933 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7933 expr18513) (.mul expr7933 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7933 expr18509) (.mul expr7933 expr18510)) (.nat 2)), (.div (.add (.mul expr7933 expr18529) (.mul expr7933 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7933 (.mul (.atom entry1360) .one)) (.mul expr7933 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7933 expr9383) (.mul expr7933 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7933 expr9401) (.mul expr7933 expr9403)) (.nat 2)), (.div (.add (.mul expr7933 expr18536) (.mul expr7933 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7933 expr9413) (.mul expr7933 expr9413)) (.nat 2)), (.div (.add (.mul expr7933 (.mul (.atom entry1361) .one)) (.mul expr7933 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7933 expr9423) (.mul expr7933 expr9425)) (.nat 2)), (.div (.add (.mul expr7933 expr9441) (.mul expr7933 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7933 expr18544) (.mul expr7933 expr18545)) (.nat 2)), (.div (.add (.mul expr7933 expr9453) (.mul expr7933 expr9455)) (.nat 2))]
def expr19735 : Term Entry := (.mul expr7935 (.mul expr7851 expr7851))
def traceBlocks5040 : List (Term Entry) := [
  (.div (.add (.mul expr7933 expr9459) (.mul expr7933 expr9459)) (.nat 2)), (.div (.add (.mul expr7933 (.mul (.atom entry416) .one)) (.mul expr7933 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7933 (.mul (.atom entry416) expr7851)) (.mul expr7933 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7933 expr1943) (.mul expr7933 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7933 expr18506) (.mul expr7933 expr18505)) (.nat 2)), (.div (.add (.mul expr7933 expr9397) (.mul expr7933 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7933 expr9437) (.mul expr7933 expr9435)) (.nat 2)), (.div (.add (.mul expr7933 expr1899) (.mul expr7933 expr1899)) (.nat 2)),
  (.div (.add (.mul expr7935 (.mul .one .one)) (.mul expr7935 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7935 (.mul expr7851 .one)) (.mul expr7935 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr19735 expr19735) (.nat 2)), (.div (.add (.mul expr7935 (.mul (.atom entry1358) .one)) (.mul expr7935 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7935 expr9324) (.mul expr7935 expr9326)) (.nat 2)), (.div (.add (.mul expr7935 expr1947) (.mul expr7935 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7935 (.mul (.atom entry1359) .one)) (.mul expr7935 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7935 expr18513) (.mul expr7935 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7935 expr18509) (.mul expr7935 expr18510)) (.nat 2)), (.div (.add (.mul expr7935 expr18529) (.mul expr7935 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7935 (.mul (.atom entry1360) .one)) (.mul expr7935 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7935 expr9383) (.mul expr7935 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7935 expr9401) (.mul expr7935 expr9403)) (.nat 2)), (.div (.add (.mul expr7935 expr18536) (.mul expr7935 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7935 expr9413) (.mul expr7935 expr9413)) (.nat 2)), (.div (.add (.mul expr7935 (.mul (.atom entry1361) .one)) (.mul expr7935 (.mul .one (.atom entry1361)))) (.nat 2))]
def expr19833 : Term Entry := (.mul (.atom entry1360) (.mul .one .one))
def expr19840 : Term Entry := (.mul (.atom entry1360) (.mul expr7851 expr7851))
def expr19850 : Term Entry := (.mul (.atom entry1360) expr1947)
def expr19865 : Term Entry := (.mul (.atom entry1360) expr18529)
def traceBlocks5064 : List (Term Entry) := [
  (.div (.add (.mul expr7935 expr9423) (.mul expr7935 expr9425)) (.nat 2)), (.div (.add (.mul expr7935 expr9441) (.mul expr7935 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7935 expr18544) (.mul expr7935 expr18545)) (.nat 2)), (.div (.add (.mul expr7935 expr9453) (.mul expr7935 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7935 expr9459) (.mul expr7935 expr9459)) (.nat 2)), (.div (.add (.mul expr7935 (.mul (.atom entry416) .one)) (.mul expr7935 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7935 (.mul (.atom entry416) expr7851)) (.mul expr7935 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7935 expr1943) (.mul expr7935 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7935 expr18506) (.mul expr7935 expr18505)) (.nat 2)), (.div (.add (.mul expr7935 expr9397) (.mul expr7935 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7935 expr9437) (.mul expr7935 expr9435)) (.nat 2)), (.div (.add (.mul expr7935 expr1899) (.mul expr7935 expr1899)) (.nat 2)),
  (.div (.add expr19833 expr19833) (.nat 2)), (.div (.add (.mul (.atom entry1360) (.mul expr7851 .one)) (.mul (.atom entry1360) (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr19840 expr19840) (.nat 2)), (.div (.add (.mul (.atom entry1360) (.mul (.atom entry1358) .one)) (.mul (.atom entry1360) (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) expr9324) expr18376) (.nat 2)), (.div (.add expr19850 expr19850) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) (.mul (.atom entry1359) .one)) (.mul (.atom entry1360) (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul (.atom entry1360) expr18513) (.mul (.atom entry1360) expr18514)) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) expr18509) (.mul (.atom entry1360) expr18510)) (.nat 2)), (.div (.add expr19865 expr19865) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) (.mul (.atom entry1360) .one)) (.mul (.atom entry1360) (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul (.atom entry1360) expr9383) (.mul (.atom entry1360) expr9385)) (.nat 2))]
def expr19884 : Term Entry := (.mul (.atom entry1360) expr9413)
def expr19907 : Term Entry := (.mul (.atom entry1360) expr9459)
def expr19932 : Term Entry := (.mul (.atom entry1360) expr1899)
def expr19935 : Term Entry := (.mul (.atom entry1361) (.mul .one .one))
def expr19942 : Term Entry := (.mul (.atom entry1361) (.mul expr7851 expr7851))
def expr19952 : Term Entry := (.mul (.atom entry1361) expr1947)
def traceBlocks5088 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry1360) expr9401) (.mul (.atom entry1360) expr9403)) (.nat 2)), (.div (.add (.mul (.atom entry1360) expr18536) (.mul (.atom entry1360) expr18537)) (.nat 2)),
  (.div (.add expr19884 expr19884) (.nat 2)), (.div (.add (.mul (.atom entry1360) (.mul (.atom entry1361) .one)) (.mul (.atom entry1360) (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) expr9423) (.mul (.atom entry1360) expr9425)) (.nat 2)), (.div (.add (.mul (.atom entry1360) expr9441) (.mul (.atom entry1360) expr9443)) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) expr18544) (.mul (.atom entry1360) expr18545)) (.nat 2)), (.div (.add (.mul (.atom entry1360) expr9453) (.mul (.atom entry1360) expr9455)) (.nat 2)),
  (.div (.add expr19907 expr19907) (.nat 2)), (.div (.add (.mul (.atom entry1360) (.mul (.atom entry416) .one)) (.mul (.atom entry1360) (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) (.mul (.atom entry416) expr7851)) expr18382) (.nat 2)), (.div (.add expr18386 (.mul (.atom entry1360) expr1941)) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) expr18506) (.mul (.atom entry1360) expr18505)) (.nat 2)), (.div (.add (.mul (.atom entry1360) expr9397) (.mul (.atom entry1360) expr9395)) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) expr9437) (.mul (.atom entry1360) expr9435)) (.nat 2)), (.div (.add expr19932 expr19932) (.nat 2)),
  (.div (.add expr19935 expr19935) (.nat 2)), (.div (.add (.mul (.atom entry1361) (.mul expr7851 .one)) (.mul (.atom entry1361) (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr19942 expr19942) (.nat 2)), (.div (.add (.mul (.atom entry1361) (.mul (.atom entry1358) .one)) (.mul (.atom entry1361) (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) expr9324) expr18426) (.nat 2)), (.div (.add expr19952 expr19952) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) (.mul (.atom entry1359) .one)) (.mul (.atom entry1361) (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul (.atom entry1361) expr18513) (.mul (.atom entry1361) expr18514)) (.nat 2))]
def expr19967 : Term Entry := (.mul (.atom entry1361) expr18529)
def expr19986 : Term Entry := (.mul (.atom entry1361) expr9413)
def expr20009 : Term Entry := (.mul (.atom entry1361) expr9459)
def expr20034 : Term Entry := (.mul (.atom entry1361) expr1899)
def expr20044 : Term Entry := (.mul expr8002 (.mul expr7851 expr7851))
def traceBlocks5112 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry1361) expr18509) (.mul (.atom entry1361) expr18510)) (.nat 2)), (.div (.add expr19967 expr19967) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) (.mul (.atom entry1360) .one)) (.mul (.atom entry1361) (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul (.atom entry1361) expr9383) (.mul (.atom entry1361) expr9385)) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) expr9401) (.mul (.atom entry1361) expr9403)) (.nat 2)), (.div (.add (.mul (.atom entry1361) expr18536) (.mul (.atom entry1361) expr18537)) (.nat 2)),
  (.div (.add expr19986 expr19986) (.nat 2)), (.div (.add (.mul (.atom entry1361) (.mul (.atom entry1361) .one)) (.mul (.atom entry1361) (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) expr9423) (.mul (.atom entry1361) expr9425)) (.nat 2)), (.div (.add (.mul (.atom entry1361) expr9441) (.mul (.atom entry1361) expr9443)) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) expr18544) (.mul (.atom entry1361) expr18545)) (.nat 2)), (.div (.add (.mul (.atom entry1361) expr9453) (.mul (.atom entry1361) expr9455)) (.nat 2)),
  (.div (.add expr20009 expr20009) (.nat 2)), (.div (.add (.mul (.atom entry1361) (.mul (.atom entry416) .one)) (.mul (.atom entry1361) (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) (.mul (.atom entry416) expr7851)) expr18432) (.nat 2)), (.div (.add expr18436 (.mul (.atom entry1361) expr1941)) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) expr18506) (.mul (.atom entry1361) expr18505)) (.nat 2)), (.div (.add (.mul (.atom entry1361) expr9397) (.mul (.atom entry1361) expr9395)) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) expr9437) (.mul (.atom entry1361) expr9435)) (.nat 2)), (.div (.add expr20034 expr20034) (.nat 2)),
  (.div (.add (.mul expr8002 (.mul .one .one)) (.mul expr8002 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr8002 (.mul expr7851 .one)) (.mul expr8002 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr20044 expr20044) (.nat 2)), (.div (.add (.mul expr8002 (.mul (.atom entry1358) .one)) (.mul expr8002 (.mul .one (.atom entry1358)))) (.nat 2))]
def traceBlocks5136 : List (Term Entry) := [
  (.div (.add (.mul expr8002 expr9324) (.mul expr8002 expr9326)) (.nat 2)), (.div (.add (.mul expr8002 expr1947) (.mul expr8002 expr1947)) (.nat 2)),
  (.div (.add (.mul expr8002 (.mul (.atom entry1359) .one)) (.mul expr8002 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr8002 expr18513) (.mul expr8002 expr18514)) (.nat 2)),
  (.div (.add (.mul expr8002 expr18509) (.mul expr8002 expr18510)) (.nat 2)), (.div (.add (.mul expr8002 expr18529) (.mul expr8002 expr18529)) (.nat 2)),
  (.div (.add (.mul expr8002 (.mul (.atom entry1360) .one)) (.mul expr8002 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr8002 expr9383) (.mul expr8002 expr9385)) (.nat 2)),
  (.div (.add (.mul expr8002 expr9401) (.mul expr8002 expr9403)) (.nat 2)), (.div (.add (.mul expr8002 expr18536) (.mul expr8002 expr18537)) (.nat 2)),
  (.div (.add (.mul expr8002 expr9413) (.mul expr8002 expr9413)) (.nat 2)), (.div (.add (.mul expr8002 (.mul (.atom entry1361) .one)) (.mul expr8002 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr8002 expr9423) (.mul expr8002 expr9425)) (.nat 2)), (.div (.add (.mul expr8002 expr9441) (.mul expr8002 expr9443)) (.nat 2)),
  (.div (.add (.mul expr8002 expr18544) (.mul expr8002 expr18545)) (.nat 2)), (.div (.add (.mul expr8002 expr9453) (.mul expr8002 expr9455)) (.nat 2)),
  (.div (.add (.mul expr8002 expr9459) (.mul expr8002 expr9459)) (.nat 2)), (.div (.add (.mul expr8002 (.mul (.atom entry416) .one)) (.mul expr8002 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr8002 (.mul (.atom entry416) expr7851)) (.mul expr8002 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr8002 expr1943) (.mul expr8002 expr1941)) (.nat 2)),
  (.div (.add (.mul expr8002 expr18506) (.mul expr8002 expr18505)) (.nat 2)), (.div (.add (.mul expr8002 expr9397) (.mul expr8002 expr9395)) (.nat 2)),
  (.div (.add (.mul expr8002 expr9437) (.mul expr8002 expr9435)) (.nat 2)), (.div (.add (.mul expr8002 expr1899) (.mul expr8002 expr1899)) (.nat 2))]
def expr20146 : Term Entry := (.mul expr7714 (.mul expr7851 expr7851))
def traceBlocks5160 : List (Term Entry) := [
  expr7717, (.div (.add (.mul expr7714 (.mul expr7851 .one)) (.mul expr7714 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr20146 expr20146) (.nat 2)), expr7728,
  (.div (.add (.mul expr7714 expr9324) (.mul expr7714 expr9326)) (.nat 2)), expr7735,
  (.div (.add (.mul expr7714 (.mul (.atom entry1359) .one)) (.mul expr7714 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7714 expr18513) (.mul expr7714 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7714 expr18509) (.mul expr7714 expr18510)) (.nat 2)), (.div (.add (.mul expr7714 expr18529) (.mul expr7714 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7714 (.mul (.atom entry1360) .one)) (.mul expr7714 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7714 expr9383) (.mul expr7714 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7714 expr9401) (.mul expr7714 expr9403)) (.nat 2)), (.div (.add (.mul expr7714 expr18536) (.mul expr7714 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7714 expr9413) (.mul expr7714 expr9413)) (.nat 2)), (.div (.add (.mul expr7714 (.mul (.atom entry1361) .one)) (.mul expr7714 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7714 expr9423) (.mul expr7714 expr9425)) (.nat 2)), (.div (.add (.mul expr7714 expr9441) (.mul expr7714 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7714 expr18544) (.mul expr7714 expr18545)) (.nat 2)), (.div (.add (.mul expr7714 expr9453) (.mul expr7714 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7714 expr9459) (.mul expr7714 expr9459)) (.nat 2)), expr7721,
  (.div (.add (.mul expr7714 (.mul (.atom entry416) expr7851)) (.mul expr7714 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7714 expr1943) (.mul expr7714 expr1941)) (.nat 2))]
def expr20232 : Term Entry := (.mul expr7737 (.mul expr7851 expr7851))
def traceBlocks5184 : List (Term Entry) := [
  (.div (.add (.mul expr7714 expr18506) (.mul expr7714 expr18505)) (.nat 2)), (.div (.add (.mul expr7714 expr9397) (.mul expr7714 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7714 expr9437) (.mul expr7714 expr9435)) (.nat 2)), expr7724,
  expr7740, (.div (.add (.mul expr7737 (.mul expr7851 .one)) (.mul expr7737 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr20232 expr20232) (.nat 2)), expr7751,
  (.div (.add (.mul expr7737 expr9324) (.mul expr7737 expr9326)) (.nat 2)), expr7758,
  (.div (.add (.mul expr7737 (.mul (.atom entry1359) .one)) (.mul expr7737 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7737 expr18513) (.mul expr7737 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7737 expr18509) (.mul expr7737 expr18510)) (.nat 2)), (.div (.add (.mul expr7737 expr18529) (.mul expr7737 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7737 (.mul (.atom entry1360) .one)) (.mul expr7737 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7737 expr9383) (.mul expr7737 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7737 expr9401) (.mul expr7737 expr9403)) (.nat 2)), (.div (.add (.mul expr7737 expr18536) (.mul expr7737 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7737 expr9413) (.mul expr7737 expr9413)) (.nat 2)), (.div (.add (.mul expr7737 (.mul (.atom entry1361) .one)) (.mul expr7737 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7737 expr9423) (.mul expr7737 expr9425)) (.nat 2)), (.div (.add (.mul expr7737 expr9441) (.mul expr7737 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7737 expr18544) (.mul expr7737 expr18545)) (.nat 2)), (.div (.add (.mul expr7737 expr9453) (.mul expr7737 expr9455)) (.nat 2))]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows23

/- Erdos1020General/CodeRows24.lean -/
section FileCodeRows24
/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr20318 : Term Entry := (.mul expr7782 (.mul expr7851 expr7851))
def traceBlocks5208 : List (Term Entry) := [
  (.div (.add (.mul expr7737 expr9459) (.mul expr7737 expr9459)) (.nat 2)), expr7744,
  (.div (.add (.mul expr7737 (.mul (.atom entry416) expr7851)) (.mul expr7737 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7737 expr1943) (.mul expr7737 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7737 expr18506) (.mul expr7737 expr18505)) (.nat 2)), (.div (.add (.mul expr7737 expr9397) (.mul expr7737 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7737 expr9437) (.mul expr7737 expr9435)) (.nat 2)), expr7747,
  expr7785, (.div (.add (.mul expr7782 (.mul expr7851 .one)) (.mul expr7782 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr20318 expr20318) (.nat 2)), expr7796,
  (.div (.add (.mul expr7782 expr9324) (.mul expr7782 expr9326)) (.nat 2)), expr7803,
  (.div (.add (.mul expr7782 (.mul (.atom entry1359) .one)) (.mul expr7782 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7782 expr18513) (.mul expr7782 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7782 expr18509) (.mul expr7782 expr18510)) (.nat 2)), (.div (.add (.mul expr7782 expr18529) (.mul expr7782 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7782 (.mul (.atom entry1360) .one)) (.mul expr7782 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7782 expr9383) (.mul expr7782 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7782 expr9401) (.mul expr7782 expr9403)) (.nat 2)), (.div (.add (.mul expr7782 expr18536) (.mul expr7782 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7782 expr9413) (.mul expr7782 expr9413)) (.nat 2)), (.div (.add (.mul expr7782 (.mul (.atom entry1361) .one)) (.mul expr7782 (.mul .one (.atom entry1361)))) (.nat 2))]
def expr20404 : Term Entry := (.mul expr7805 (.mul expr7851 expr7851))
def traceBlocks5232 : List (Term Entry) := [
  (.div (.add (.mul expr7782 expr9423) (.mul expr7782 expr9425)) (.nat 2)), (.div (.add (.mul expr7782 expr9441) (.mul expr7782 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7782 expr18544) (.mul expr7782 expr18545)) (.nat 2)), (.div (.add (.mul expr7782 expr9453) (.mul expr7782 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7782 expr9459) (.mul expr7782 expr9459)) (.nat 2)), expr7789,
  (.div (.add (.mul expr7782 (.mul (.atom entry416) expr7851)) (.mul expr7782 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7782 expr1943) (.mul expr7782 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7782 expr18506) (.mul expr7782 expr18505)) (.nat 2)), (.div (.add (.mul expr7782 expr9397) (.mul expr7782 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7782 expr9437) (.mul expr7782 expr9435)) (.nat 2)), expr7792,
  expr7808, (.div (.add (.mul expr7805 (.mul expr7851 .one)) (.mul expr7805 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr20404 expr20404) (.nat 2)), expr7819,
  (.div (.add (.mul expr7805 expr9324) (.mul expr7805 expr9326)) (.nat 2)), expr7826,
  (.div (.add (.mul expr7805 (.mul (.atom entry1359) .one)) (.mul expr7805 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7805 expr18513) (.mul expr7805 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7805 expr18509) (.mul expr7805 expr18510)) (.nat 2)), (.div (.add (.mul expr7805 expr18529) (.mul expr7805 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7805 (.mul (.atom entry1360) .one)) (.mul expr7805 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7805 expr9383) (.mul expr7805 expr9385)) (.nat 2))]
def expr20487 : Term Entry := (.mul (.mul expr7714 expr7737) (.mul .one .one))
def expr20494 : Term Entry := (.mul (.mul expr7714 expr7737) expr1899)
def expr20505 : Term Entry := (.mul (.mul expr7714 expr7737) expr1947)
def traceBlocks5256 : List (Term Entry) := [
  (.div (.add (.mul expr7805 expr9401) (.mul expr7805 expr9403)) (.nat 2)), (.div (.add (.mul expr7805 expr18536) (.mul expr7805 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7805 expr9413) (.mul expr7805 expr9413)) (.nat 2)), (.div (.add (.mul expr7805 (.mul (.atom entry1361) .one)) (.mul expr7805 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7805 expr9423) (.mul expr7805 expr9425)) (.nat 2)), (.div (.add (.mul expr7805 expr9441) (.mul expr7805 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7805 expr18544) (.mul expr7805 expr18545)) (.nat 2)), (.div (.add (.mul expr7805 expr9453) (.mul expr7805 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7805 expr9459) (.mul expr7805 expr9459)) (.nat 2)), expr7812,
  (.div (.add (.mul expr7805 (.mul (.atom entry416) expr7851)) (.mul expr7805 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7805 expr1943) (.mul expr7805 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7805 expr18506) (.mul expr7805 expr18505)) (.nat 2)), (.div (.add (.mul expr7805 expr9397) (.mul expr7805 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7805 expr9437) (.mul expr7805 expr9435)) (.nat 2)), expr7815,
  (.div (.add expr20487 expr20487) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) (.mul (.atom entry416) .one)) (.mul (.mul expr7714 expr7737) (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add expr20494 expr20494) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) (.mul (.atom entry1358) .one)) (.mul (.mul expr7714 expr7737) (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) expr1941) (.mul (.mul expr7714 expr7737) expr1943)) (.nat 2)), (.div (.add expr20505 expr20505) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) (.mul expr7851 .one)) (.mul (.mul expr7714 expr7737) (.mul .one expr7851))) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7714 expr7737) (.mul (.atom entry416) expr7851))) (.nat 2))]
def expr20520 : Term Entry := (.mul (.mul expr7714 expr7737) (.mul expr7851 expr7851))
def expr20539 : Term Entry := (.mul (.mul expr7714 expr7737) expr9413)
def expr20562 : Term Entry := (.mul (.mul expr7714 expr7737) expr9459)
def expr20566 : Term Entry := (.mul (.mul expr7782 expr7805) (.mul .one .one))
def expr20573 : Term Entry := (.mul (.mul expr7782 expr7805) expr1899)
def expr20584 : Term Entry := (.mul (.mul expr7782 expr7805) expr1947)
def expr20599 : Term Entry := (.mul (.mul expr7782 expr7805) (.mul expr7851 expr7851))
def traceBlocks5280 : List (Term Entry) := [
  (.div (.add (.mul (.mul expr7714 expr7737) expr9326) (.mul (.mul expr7714 expr7737) expr9324)) (.nat 2)), (.div (.add expr20520 expr20520) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) (.mul (.atom entry1360) .one)) (.mul (.mul expr7714 expr7737) (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) expr9395) (.mul (.mul expr7714 expr7737) expr9397)) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) expr9401) (.mul (.mul expr7714 expr7737) expr9403)) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) expr9383) (.mul (.mul expr7714 expr7737) expr9385)) (.nat 2)),
  (.div (.add expr20539 expr20539) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) (.mul (.atom entry1361) .one)) (.mul (.mul expr7714 expr7737) (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) expr9435) (.mul (.mul expr7714 expr7737) expr9437)) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) expr9441) (.mul (.mul expr7714 expr7737) expr9443)) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) expr9423) (.mul (.mul expr7714 expr7737) expr9425)) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) expr9453) (.mul (.mul expr7714 expr7737) expr9455)) (.nat 2)),
  (.div (.add expr20562 expr20562) (.nat 2)), (.div (.add expr20566 expr20566) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) (.mul (.atom entry416) .one)) (.mul (.mul expr7782 expr7805) (.mul .one (.atom entry416)))) (.nat 2)), (.div (.add expr20573 expr20573) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) (.mul (.atom entry1358) .one)) (.mul (.mul expr7782 expr7805) (.mul .one (.atom entry1358)))) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) expr1941) (.mul (.mul expr7782 expr7805) expr1943)) (.nat 2)),
  (.div (.add expr20584 expr20584) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) (.mul expr7851 .one)) (.mul (.mul expr7782 expr7805) (.mul .one expr7851))) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7782 expr7805) (.mul (.atom entry416) expr7851))) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) expr9326) (.mul (.mul expr7782 expr7805) expr9324)) (.nat 2)),
  (.div (.add expr20599 expr20599) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) (.mul (.atom entry1360) .one)) (.mul (.mul expr7782 expr7805) (.mul .one (.atom entry1360)))) (.nat 2))]
def expr20618 : Term Entry := (.mul (.mul expr7782 expr7805) expr9413)
def expr20641 : Term Entry := (.mul (.mul expr7782 expr7805) expr9459)
def expr20644 : Term Entry := (.mul (.sub .one (.atom entry1360)) (.mul .one .one))
def expr20651 : Term Entry := (.mul (.sub .one (.atom entry1360)) expr1899)
def expr20662 : Term Entry := (.mul (.sub .one (.atom entry1360)) expr1947)
def expr20677 : Term Entry := (.mul (.sub .one (.atom entry1360)) (.mul expr7851 expr7851))
def traceBlocks5304 : List (Term Entry) := [
  (.div (.add (.mul (.mul expr7782 expr7805) expr9395) (.mul (.mul expr7782 expr7805) expr9397)) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) expr9401) (.mul (.mul expr7782 expr7805) expr9403)) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) expr9383) (.mul (.mul expr7782 expr7805) expr9385)) (.nat 2)), (.div (.add expr20618 expr20618) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) (.mul (.atom entry1361) .one)) (.mul (.mul expr7782 expr7805) (.mul .one (.atom entry1361)))) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) expr9435) (.mul (.mul expr7782 expr7805) expr9437)) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) expr9441) (.mul (.mul expr7782 expr7805) expr9443)) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) expr9423) (.mul (.mul expr7782 expr7805) expr9425)) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) expr9453) (.mul (.mul expr7782 expr7805) expr9455)) (.nat 2)), (.div (.add expr20641 expr20641) (.nat 2)),
  (.div (.add expr20644 expr20644) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul (.atom entry416) .one)) (.mul (.sub .one (.atom entry1360)) (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add expr20651 expr20651) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul (.atom entry1358) .one)) (.mul (.sub .one (.atom entry1360)) (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) expr1941) (.mul (.sub .one (.atom entry1360)) expr1943)) (.nat 2)), (.div (.add expr20662 expr20662) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul expr7851 .one)) (.mul (.sub .one (.atom entry1360)) (.mul .one expr7851))) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul expr7851 (.atom entry416))) (.mul (.sub .one (.atom entry1360)) (.mul (.atom entry416) expr7851))) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) expr9326) (.mul (.sub .one (.atom entry1360)) expr9324)) (.nat 2)), (.div (.add expr20677 expr20677) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul (.atom entry1360) .one)) (.mul (.sub .one (.atom entry1360)) (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) expr9395) (.mul (.sub .one (.atom entry1360)) expr9397)) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) expr9401) (.mul (.sub .one (.atom entry1360)) expr9403)) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) expr9383) (.mul (.sub .one (.atom entry1360)) expr9385)) (.nat 2))]
def expr20696 : Term Entry := (.mul (.sub .one (.atom entry1360)) expr9413)
def expr20719 : Term Entry := (.mul (.sub .one (.atom entry1360)) expr9459)
def expr20722 : Term Entry := (.mul (.atom entry1353) (.mul .one .one))
def expr20729 : Term Entry := (.mul (.atom entry1353) expr1899)
def expr20739 : Term Entry := (.mul (.atom entry1353) expr1947)
def expr20752 : Term Entry := (.mul (.atom entry1353) (.mul expr7851 expr7851))
def expr20771 : Term Entry := (.mul (.atom entry1353) expr9413)
def traceBlocks5328 : List (Term Entry) := [
  (.div (.add expr20696 expr20696) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul (.atom entry1361) .one)) (.mul (.sub .one (.atom entry1360)) (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) expr9435) (.mul (.sub .one (.atom entry1360)) expr9437)) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) expr9441) (.mul (.sub .one (.atom entry1360)) expr9443)) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) expr9423) (.mul (.sub .one (.atom entry1360)) expr9425)) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) expr9453) (.mul (.sub .one (.atom entry1360)) expr9455)) (.nat 2)),
  (.div (.add expr20719 expr20719) (.nat 2)), (.div (.add expr20722 expr20722) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) (.mul (.atom entry416) .one)) (.mul (.atom entry1353) (.mul .one (.atom entry416)))) (.nat 2)), (.div (.add expr20729 expr20729) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) (.mul (.atom entry1358) .one)) (.mul (.atom entry1353) (.mul .one (.atom entry1358)))) (.nat 2)), (.div (.add (.mul (.atom entry1353) expr1941) expr18151) (.nat 2)),
  (.div (.add expr20739 expr20739) (.nat 2)), (.div (.add (.mul (.atom entry1353) (.mul expr7851 .one)) (.mul (.atom entry1353) (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr18128 (.mul (.atom entry1353) (.mul (.atom entry416) expr7851))) (.nat 2)), (.div (.add expr18093 (.mul (.atom entry1353) expr9324)) (.nat 2)),
  (.div (.add expr20752 expr20752) (.nat 2)), (.div (.add (.mul (.atom entry1353) (.mul (.atom entry1360) .one)) (.mul (.atom entry1353) (.mul .one (.atom entry1360)))) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) expr9395) (.mul (.atom entry1353) expr9397)) (.nat 2)), (.div (.add (.mul (.atom entry1353) expr9401) (.mul (.atom entry1353) expr9403)) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) expr9383) (.mul (.atom entry1353) expr9385)) (.nat 2)), (.div (.add expr20771 expr20771) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) (.mul (.atom entry1361) .one)) (.mul (.atom entry1353) (.mul .one (.atom entry1361)))) (.nat 2)), (.div (.add (.mul (.atom entry1353) expr9435) (.mul (.atom entry1353) expr9437)) (.nat 2))]
def expr20794 : Term Entry := (.mul (.atom entry1353) expr9459)
def expr20830 : Term Entry := (.mul expr7887 (.mul expr7851 expr7851))
def traceBlocks5352 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry1353) expr9441) (.mul (.atom entry1353) expr9443)) (.nat 2)), (.div (.add (.mul (.atom entry1353) expr9423) (.mul (.atom entry1353) expr9425)) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) expr9453) (.mul (.atom entry1353) expr9455)) (.nat 2)), (.div (.add expr20794 expr20794) (.nat 2)),
  (.div (.add (.mul expr7887 (.mul .one .one)) (.mul expr7887 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7887 (.mul (.atom entry416) .one)) (.mul expr7887 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7887 expr1899) (.mul expr7887 expr1899)) (.nat 2)), (.div (.add (.mul expr7887 (.mul (.atom entry1358) .one)) (.mul expr7887 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7887 expr1941) (.mul expr7887 expr1943)) (.nat 2)), (.div (.add (.mul expr7887 expr1947) (.mul expr7887 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7887 (.mul expr7851 .one)) (.mul expr7887 (.mul .one expr7851))) (.nat 2)), (.div (.add (.mul expr7887 (.mul expr7851 (.atom entry416))) (.mul expr7887 (.mul (.atom entry416) expr7851))) (.nat 2)),
  (.div (.add (.mul expr7887 expr9326) (.mul expr7887 expr9324)) (.nat 2)), (.div (.add expr20830 expr20830) (.nat 2)),
  (.div (.add (.mul expr7887 (.mul (.atom entry1360) .one)) (.mul expr7887 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7887 expr9395) (.mul expr7887 expr9397)) (.nat 2)),
  (.div (.add (.mul expr7887 expr9401) (.mul expr7887 expr9403)) (.nat 2)), (.div (.add (.mul expr7887 expr9383) (.mul expr7887 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7887 expr9413) (.mul expr7887 expr9413)) (.nat 2)), (.div (.add (.mul expr7887 (.mul (.atom entry1361) .one)) (.mul expr7887 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7887 expr9435) (.mul expr7887 expr9437)) (.nat 2)), (.div (.add (.mul expr7887 expr9441) (.mul expr7887 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7887 expr9423) (.mul expr7887 expr9425)) (.nat 2)), (.div (.add (.mul expr7887 expr9453) (.mul expr7887 expr9455)) (.nat 2))]
def expr20875 : Term Entry := (.mul (.add expr7945 expr7955) (.mul .one .one))
def expr20882 : Term Entry := (.mul (.add expr7945 expr7955) expr1899)
def expr20893 : Term Entry := (.mul (.add expr7945 expr7955) expr1947)
def expr20908 : Term Entry := (.mul (.add expr7945 expr7955) (.mul expr7851 expr7851))
def expr20927 : Term Entry := (.mul (.add expr7945 expr7955) expr9413)
def expr20950 : Term Entry := (.mul (.add expr7945 expr7955) expr9459)
def expr20953 : Term Entry := (.sub .one (.add expr7945 expr7955))
def expr20954 : Term Entry := (.mul expr20953 (.mul .one .one))
def traceBlocks5376 : List (Term Entry) := [
  (.div (.add (.mul expr7887 expr9459) (.mul expr7887 expr9459)) (.nat 2)), (.div (.add expr20875 expr20875) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) (.mul (.atom entry416) .one)) (.mul (.add expr7945 expr7955) (.mul .one (.atom entry416)))) (.nat 2)), (.div (.add expr20882 expr20882) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) (.mul (.atom entry1358) .one)) (.mul (.add expr7945 expr7955) (.mul .one (.atom entry1358)))) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) expr1941) (.mul (.add expr7945 expr7955) expr1943)) (.nat 2)),
  (.div (.add expr20893 expr20893) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) (.mul expr7851 .one)) (.mul (.add expr7945 expr7955) (.mul .one expr7851))) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) (.mul expr7851 (.atom entry416))) (.mul (.add expr7945 expr7955) (.mul (.atom entry416) expr7851))) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) expr9326) (.mul (.add expr7945 expr7955) expr9324)) (.nat 2)),
  (.div (.add expr20908 expr20908) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) (.mul (.atom entry1360) .one)) (.mul (.add expr7945 expr7955) (.mul .one (.atom entry1360)))) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) expr9395) (.mul (.add expr7945 expr7955) expr9397)) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) expr9401) (.mul (.add expr7945 expr7955) expr9403)) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) expr9383) (.mul (.add expr7945 expr7955) expr9385)) (.nat 2)), (.div (.add expr20927 expr20927) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) (.mul (.atom entry1361) .one)) (.mul (.add expr7945 expr7955) (.mul .one (.atom entry1361)))) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) expr9435) (.mul (.add expr7945 expr7955) expr9437)) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) expr9441) (.mul (.add expr7945 expr7955) expr9443)) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) expr9423) (.mul (.add expr7945 expr7955) expr9425)) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) expr9453) (.mul (.add expr7945 expr7955) expr9455)) (.nat 2)), (.div (.add expr20950 expr20950) (.nat 2)),
  (.div (.add expr20954 expr20954) (.nat 2)), (.div (.add (.mul expr20953 (.mul (.atom entry416) .one)) (.mul expr20953 (.mul .one (.atom entry416)))) (.nat 2))]
def expr20987 : Term Entry := (.mul expr20953 (.mul expr7851 expr7851))
def traceBlocks5400 : List (Term Entry) := [
  (.div (.add (.mul expr20953 expr1899) (.mul expr20953 expr1899)) (.nat 2)), (.div (.add (.mul expr20953 (.mul (.atom entry1358) .one)) (.mul expr20953 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr20953 expr1941) (.mul expr20953 expr1943)) (.nat 2)), (.div (.add (.mul expr20953 expr1947) (.mul expr20953 expr1947)) (.nat 2)),
  (.div (.add (.mul expr20953 (.mul expr7851 .one)) (.mul expr20953 (.mul .one expr7851))) (.nat 2)), (.div (.add (.mul expr20953 (.mul expr7851 (.atom entry416))) (.mul expr20953 (.mul (.atom entry416) expr7851))) (.nat 2)),
  (.div (.add (.mul expr20953 expr9326) (.mul expr20953 expr9324)) (.nat 2)), (.div (.add expr20987 expr20987) (.nat 2)),
  (.div (.add (.mul expr20953 (.mul (.atom entry1360) .one)) (.mul expr20953 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr20953 expr9395) (.mul expr20953 expr9397)) (.nat 2)),
  (.div (.add (.mul expr20953 expr9401) (.mul expr20953 expr9403)) (.nat 2)), (.div (.add (.mul expr20953 expr9383) (.mul expr20953 expr9385)) (.nat 2)),
  (.div (.add (.mul expr20953 expr9413) (.mul expr20953 expr9413)) (.nat 2)), (.div (.add (.mul expr20953 (.mul (.atom entry1361) .one)) (.mul expr20953 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr20953 expr9435) (.mul expr20953 expr9437)) (.nat 2)), (.div (.add (.mul expr20953 expr9441) (.mul expr20953 expr9443)) (.nat 2)),
  (.div (.add (.mul expr20953 expr9423) (.mul expr20953 expr9425)) (.nat 2)), (.div (.add (.mul expr20953 expr9453) (.mul expr20953 expr9455)) (.nat 2)),
  (.div (.add (.mul expr20953 expr9459) (.mul expr20953 expr9459)) (.nat 2))]
def traceBlocks : List (Term Entry) :=
  traceBlocks2280 ++ traceBlocks2304 ++ traceBlocks2328 ++ traceBlocks2352 ++ traceBlocks2376 ++
  traceBlocks2400 ++ traceBlocks2424 ++ traceBlocks2448 ++ traceBlocks2472 ++ traceBlocks2496 ++
  traceBlocks2520 ++ traceBlocks2544 ++ traceBlocks2568 ++ traceBlocks2592 ++ traceBlocks2616 ++
  traceBlocks2640 ++ traceBlocks2664 ++ traceBlocks2688 ++ traceBlocks2712 ++ traceBlocks2736 ++
  traceBlocks2760 ++ traceBlocks2784 ++ traceBlocks2808 ++ traceBlocks2832 ++ traceBlocks2856 ++
  traceBlocks2880 ++ traceBlocks2904 ++ traceBlocks2928 ++ traceBlocks2952 ++ traceBlocks2976 ++
  traceBlocks3000 ++ traceBlocks3024 ++ traceBlocks3048 ++ traceBlocks3072 ++ traceBlocks3096 ++
  traceBlocks3120 ++ traceBlocks3144 ++ traceBlocks3168 ++ traceBlocks3192 ++ traceBlocks3216 ++
  traceBlocks3240 ++ traceBlocks3264 ++ traceBlocks3288 ++ traceBlocks3312 ++ traceBlocks3336 ++
  traceBlocks3360 ++ traceBlocks3384 ++ traceBlocks3408 ++ traceBlocks3432 ++ traceBlocks3456 ++
  traceBlocks3480 ++ traceBlocks3504 ++ traceBlocks3528 ++ traceBlocks3552 ++ traceBlocks3576 ++
  traceBlocks3600 ++ traceBlocks3624 ++ traceBlocks3648 ++ traceBlocks3672 ++ traceBlocks3696 ++
  traceBlocks3720 ++ traceBlocks3744 ++ traceBlocks3768 ++ traceBlocks3792 ++ traceBlocks3816 ++
  traceBlocks3840 ++ traceBlocks3864 ++ traceBlocks3888 ++ traceBlocks3912 ++ traceBlocks3936 ++
  traceBlocks3960 ++ traceBlocks3984 ++ traceBlocks4008 ++ traceBlocks4032 ++ traceBlocks4056 ++
  traceBlocks4080 ++ traceBlocks4104 ++ traceBlocks4128 ++ traceBlocks4152 ++ traceBlocks4176 ++
  traceBlocks4200 ++ traceBlocks4224 ++ traceBlocks4248 ++ traceBlocks4272 ++ traceBlocks4296 ++
  traceBlocks4320 ++ traceBlocks4344 ++ traceBlocks4368 ++ traceBlocks4392 ++ traceBlocks4416 ++
  traceBlocks4440 ++ traceBlocks4464 ++ traceBlocks4488 ++ traceBlocks4512 ++ traceBlocks4536 ++
  traceBlocks4560 ++ traceBlocks4584 ++ traceBlocks4608 ++ traceBlocks4632 ++ traceBlocks4656 ++
  traceBlocks4680 ++ traceBlocks4704 ++ traceBlocks4728 ++ traceBlocks4752 ++ traceBlocks4776 ++
  traceBlocks4800 ++ traceBlocks4824 ++ traceBlocks4848 ++ traceBlocks4872 ++ traceBlocks4896 ++
  traceBlocks4920 ++ traceBlocks4944 ++ traceBlocks4968 ++ traceBlocks4992 ++ traceBlocks5016 ++
  traceBlocks5040 ++ traceBlocks5064 ++ traceBlocks5088 ++ traceBlocks5112 ++ traceBlocks5136 ++
  traceBlocks5160 ++ traceBlocks5184 ++ traceBlocks5208 ++ traceBlocks5232 ++ traceBlocks5256 ++
  traceBlocks5280 ++ traceBlocks5304 ++ traceBlocks5328 ++ traceBlocks5352 ++ traceBlocks5376 ++
  traceBlocks5400

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeRows24

/- Erdos1020General/CodeChunks.lean -/
section FileCodeChunks
/-! Match the equation and scalar lists, and distribute lower triangles over joins. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def readEntry {n m r : ℕ} (z : Region) (v : Book n m r) :=
  value (original n m r z) (Entry.actual v)

theorem pack_append (l g : List Sheet) : package (l++g) = package l ++ package g := by
  induction l with
  | nil => simp [package]
  | cons a l ih => simp only [List.cons_append,package,ih,List.append_assoc]

theorem eqRows_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    eqRows.map (readEntry z v) = v.splice.equalities := by code_refl

theorem baseRows_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    baseRows.map (readEntry z v) = (v.splice.core z).scalars := by code_refl

theorem traceRows_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    traceRows.map (readEntry z v) = (v.splice.markedPanel z).scalars := by code_refl

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeChunks

/- Erdos1020General/CodeBase.lean -/
section FileCodeBase
/-! Check 12 consecutive groups of lower triangles at their original offsets. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def basePiece0 : List (Term Entry) :=
  baseBlocks16 ++ baseBlocks40 ++ baseBlocks64 ++ baseBlocks88 ++ baseBlocks112 ++ baseBlocks136 ++ baseBlocks160 ++ (baseBlocks184.take 10)

theorem basePiece0_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece0.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 0).take 8) := by code_refl

def basePiece8 : List (Term Entry) :=
  (baseBlocks184.drop 10) ++ baseBlocks208 ++ baseBlocks232 ++ baseBlocks256 ++ baseBlocks280 ++ baseBlocks304 ++ baseBlocks328 ++ baseBlocks352 ++ baseBlocks376 ++ (baseBlocks400.take 4)

theorem basePiece8_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece8.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 8).take 1) := by code_refl

def basePiece9 : List (Term Entry) :=
  (baseBlocks400.drop 4) ++ baseBlocks424 ++ baseBlocks448 ++ baseBlocks472 ++ (baseBlocks496.take 13)

theorem basePiece9_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece9.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 9).take 1) := by code_refl

def basePiece10 : List (Term Entry) :=
  (baseBlocks496.drop 13) ++ baseBlocks520 ++ baseBlocks544 ++ baseBlocks568 ++ baseBlocks592 ++ baseBlocks616 ++ baseBlocks640 ++ baseBlocks664 ++ baseBlocks688 ++ (baseBlocks712.take 7)

theorem basePiece10_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece10.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 10).take 1) := by code_refl

def basePiece11 : List (Term Entry) :=
  (baseBlocks712.drop 7) ++ baseBlocks736 ++ baseBlocks760 ++ baseBlocks784 ++ (baseBlocks808.take 16)

theorem basePiece11_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece11.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 11).take 1) := by code_refl

def basePiece12 : List (Term Entry) :=
  (baseBlocks808.drop 16) ++ baseBlocks832 ++ baseBlocks856 ++ baseBlocks880 ++ baseBlocks904 ++ baseBlocks928 ++ baseBlocks952 ++ baseBlocks976 ++ baseBlocks1000 ++ (baseBlocks1024.take 10)

theorem basePiece12_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece12.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 12).take 1) := by code_refl

def basePiece13 : List (Term Entry) :=
  (baseBlocks1024.drop 10) ++ baseBlocks1048 ++ baseBlocks1072 ++ baseBlocks1096 ++ (baseBlocks1120.take 19)

theorem basePiece13_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece13.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 13).take 1) := by code_refl

def basePiece14 : List (Term Entry) :=
  (baseBlocks1120.drop 19) ++ baseBlocks1144 ++ baseBlocks1168 ++ baseBlocks1192 ++ baseBlocks1216 ++ baseBlocks1240 ++ baseBlocks1264 ++ baseBlocks1288 ++ baseBlocks1312 ++ (baseBlocks1336.take 13)

theorem basePiece14_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece14.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 14).take 1) := by code_refl

def basePiece15 : List (Term Entry) :=
  (baseBlocks1336.drop 13) ++ baseBlocks1360 ++ baseBlocks1384 ++ baseBlocks1408 ++ (baseBlocks1432.take 22)

theorem basePiece15_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece15.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 15).take 1) := by code_refl

def basePiece16 : List (Term Entry) :=
  (baseBlocks1432.drop 22) ++ baseBlocks1456 ++ baseBlocks1480 ++ baseBlocks1504 ++ baseBlocks1528 ++ baseBlocks1552 ++ baseBlocks1576 ++ baseBlocks1600 ++ baseBlocks1624 ++ (baseBlocks1648.take 16)

theorem basePiece16_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece16.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 16).take 1) := by code_refl

def basePiece17 : List (Term Entry) :=
  (baseBlocks1648.drop 16) ++ baseBlocks1672 ++ baseBlocks1696 ++ baseBlocks1720 ++ baseBlocks1744 ++ baseBlocks1768 ++ baseBlocks1792 ++ baseBlocks1816 ++ baseBlocks1840 ++ (baseBlocks1864.take 10)

theorem basePiece17_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece17.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 17).take 6) := by code_refl

def basePiece23 : List (Term Entry) :=
  (baseBlocks1864.drop 10) ++ baseBlocks1888 ++ baseBlocks1912 ++ baseBlocks1936 ++ baseBlocks1960 ++ baseBlocks1984 ++ baseBlocks2008 ++ baseBlocks2032 ++ (baseBlocks2056.take 6)

theorem basePiece23_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece23.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 23).take 18) := by code_refl

def baseData : List (Term Entry) :=
  basePiece0 ++ basePiece8 ++ basePiece9 ++ basePiece10 ++ basePiece11 ++ basePiece12 ++ basePiece13 ++ basePiece14 ++ basePiece15 ++ basePiece16 ++ basePiece17 ++ basePiece23

theorem baseData_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    baseData.map (readEntry z v) = package ((v.splice.core z).blocks) := by
  have eq : (v.splice.core z).blocks =
      ((((v.splice.core z).blocks).drop 0).take 8) ++
      ((((v.splice.core z).blocks).drop 8).take 1) ++
      ((((v.splice.core z).blocks).drop 9).take 1) ++
      ((((v.splice.core z).blocks).drop 10).take 1) ++
      ((((v.splice.core z).blocks).drop 11).take 1) ++
      ((((v.splice.core z).blocks).drop 12).take 1) ++
      ((((v.splice.core z).blocks).drop 13).take 1) ++
      ((((v.splice.core z).blocks).drop 14).take 1) ++
      ((((v.splice.core z).blocks).drop 15).take 1) ++
      ((((v.splice.core z).blocks).drop 16).take 1) ++
      ((((v.splice.core z).blocks).drop 17).take 6) ++
      ((((v.splice.core z).blocks).drop 23).take 18) := by code_refl
  rw [eq]
  simp only [baseData,List.map_append,pack_append,basePiece0_checked ,basePiece8_checked ,basePiece9_checked ,basePiece10_checked ,basePiece11_checked ,basePiece12_checked ,basePiece13_checked ,basePiece14_checked ,basePiece15_checked ,basePiece16_checked ,basePiece17_checked ,basePiece23_checked]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeBase

/- Erdos1020General/CodeLayout.lean -/
section FileCodeLayout
/-! Check 19 consecutive groups of lower triangles at their original offsets. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def tracePiece0 : List (Term Entry) :=
  traceBlocks2280 ++ traceBlocks2304 ++ traceBlocks2328 ++ traceBlocks2352 ++ traceBlocks2376 ++ (traceBlocks2400.take 13)

theorem tracePiece0_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece0.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 0).take 23) := by code_refl

def tracePiece23 : List (Term Entry) :=
  (traceBlocks2400.drop 13) ++ traceBlocks2424 ++ traceBlocks2448 ++ traceBlocks2472 ++ traceBlocks2496 ++ traceBlocks2520 ++ (traceBlocks2544.take 2)

theorem tracePiece23_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece23.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 23).take 2) := by code_refl

def tracePiece25 : List (Term Entry) :=
  (traceBlocks2544.drop 2) ++ traceBlocks2568 ++ traceBlocks2592 ++ traceBlocks2616 ++ traceBlocks2640 ++ traceBlocks2664 ++ traceBlocks2688 ++ traceBlocks2712 ++ (traceBlocks2736.take 17)

theorem tracePiece25_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece25.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 25).take 2) := by code_refl

def tracePiece27 : List (Term Entry) :=
  (traceBlocks2736.drop 17) ++ traceBlocks2760 ++ traceBlocks2784 ++ traceBlocks2808 ++ traceBlocks2832 ++ traceBlocks2856 ++ traceBlocks2880 ++ traceBlocks2904 ++ traceBlocks2928 ++ (traceBlocks2952.take 11)

theorem tracePiece27_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece27.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 27).take 2) := by code_refl

def tracePiece29 : List (Term Entry) :=
  (traceBlocks2952.drop 11) ++ traceBlocks2976 ++ traceBlocks3000 ++ traceBlocks3024 ++ traceBlocks3048 ++ traceBlocks3072 ++ traceBlocks3096 ++ traceBlocks3120 ++ (traceBlocks3144.take 18)

theorem tracePiece29_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece29.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 29).take 2) := by code_refl

def tracePiece31 : List (Term Entry) :=
  (traceBlocks3144.drop 18) ++ traceBlocks3168 ++ traceBlocks3192 ++ traceBlocks3216 ++ traceBlocks3240 ++ traceBlocks3264 ++ (traceBlocks3288.take 15)

theorem tracePiece31_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece31.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 31).take 2) := by code_refl

def tracePiece33 : List (Term Entry) :=
  (traceBlocks3288.drop 15) ++ traceBlocks3312 ++ traceBlocks3336 ++ traceBlocks3360 ++ traceBlocks3384

theorem tracePiece33_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece33.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 33).take 1) := by code_refl

def tracePiece34 : List (Term Entry) :=
  traceBlocks3408 ++ traceBlocks3432 ++ traceBlocks3456 ++ traceBlocks3480 ++ traceBlocks3504 ++ traceBlocks3528 ++ traceBlocks3552 ++ (traceBlocks3576.take 3)

theorem tracePiece34_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece34.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 34).take 1) := by code_refl

def tracePiece35 : List (Term Entry) :=
  (traceBlocks3576.drop 3) ++ traceBlocks3600 ++ traceBlocks3624 ++ traceBlocks3648 ++ traceBlocks3672 ++ traceBlocks3696 ++ traceBlocks3720 ++ traceBlocks3744 ++ (traceBlocks3768.take 21)

theorem tracePiece35_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece35.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 35).take 2) := by code_refl

def tracePiece37 : List (Term Entry) :=
  (traceBlocks3768.drop 21) ++ traceBlocks3792 ++ traceBlocks3816 ++ traceBlocks3840 ++ traceBlocks3864 ++ traceBlocks3888 ++ traceBlocks3912 ++ traceBlocks3936 ++ traceBlocks3960 ++ (traceBlocks3984.take 4)

theorem tracePiece37_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece37.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 37).take 2) := by code_refl

def tracePiece39 : List (Term Entry) :=
  (traceBlocks3984.drop 4) ++ traceBlocks4008 ++ traceBlocks4032 ++ traceBlocks4056 ++ traceBlocks4080 ++ traceBlocks4104 ++ (traceBlocks4128.take 1)

theorem tracePiece39_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece39.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 39).take 2) := by code_refl

def tracePiece41 : List (Term Entry) :=
  (traceBlocks4128.drop 1) ++ traceBlocks4152 ++ traceBlocks4176 ++ traceBlocks4200 ++ (traceBlocks4224.take 10)

theorem tracePiece41_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece41.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 41).take 1) := by code_refl

def tracePiece42 : List (Term Entry) :=
  (traceBlocks4224.drop 10) ++ traceBlocks4248 ++ traceBlocks4272 ++ traceBlocks4296 ++ traceBlocks4320 ++ traceBlocks4344 ++ traceBlocks4368 ++ (traceBlocks4392.take 13)

theorem tracePiece42_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece42.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 42).take 1) := by code_refl

def tracePiece43 : List (Term Entry) :=
  (traceBlocks4392.drop 13) ++ traceBlocks4416 ++ traceBlocks4440 ++ traceBlocks4464 ++ (traceBlocks4488.take 22)

theorem tracePiece43_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece43.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 43).take 1) := by code_refl

def tracePiece44 : List (Term Entry) :=
  (traceBlocks4488.drop 22) ++ traceBlocks4512 ++ traceBlocks4536 ++ traceBlocks4560 ++ traceBlocks4584 ++ traceBlocks4608 ++ traceBlocks4632 ++ (traceBlocks4656.take 7)

theorem tracePiece44_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece44.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 44).take 1) := by code_refl

def tracePiece45 : List (Term Entry) :=
  (traceBlocks4656.drop 7) ++ traceBlocks4680 ++ traceBlocks4704 ++ traceBlocks4728 ++ traceBlocks4752 ++ traceBlocks4776 ++ traceBlocks4800 ++ traceBlocks4824 ++ traceBlocks4848 ++ (traceBlocks4872.take 8)

theorem tracePiece45_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece45.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 45).take 5) := by code_refl

def tracePiece50 : List (Term Entry) :=
  (traceBlocks4872.drop 8) ++ traceBlocks4896 ++ traceBlocks4920 ++ traceBlocks4944 ++ traceBlocks4968 ++ traceBlocks4992 ++ traceBlocks5016 ++ traceBlocks5040 ++ traceBlocks5064 ++ (traceBlocks5088.take 16)

theorem tracePiece50_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece50.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 50).take 8) := by code_refl

def tracePiece58 : List (Term Entry) :=
  (traceBlocks5088.drop 16) ++ traceBlocks5112 ++ traceBlocks5136 ++ traceBlocks5160 ++ traceBlocks5184 ++ traceBlocks5208 ++ traceBlocks5232 ++ traceBlocks5256 ++ traceBlocks5280 ++ (traceBlocks5304.take 10)

theorem tracePiece58_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece58.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 58).take 8) := by code_refl

def tracePiece66 : List (Term Entry) :=
  (traceBlocks5304.drop 10) ++ traceBlocks5328 ++ traceBlocks5352 ++ traceBlocks5376 ++ (traceBlocks5400.take 19)

theorem tracePiece66_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece66.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 66).take 5) := by code_refl

def traceData : List (Term Entry) :=
  tracePiece0 ++ tracePiece23 ++ tracePiece25 ++ tracePiece27 ++ tracePiece29 ++ tracePiece31 ++ tracePiece33 ++ tracePiece34 ++ tracePiece35 ++ tracePiece37 ++ tracePiece39 ++ tracePiece41 ++ tracePiece42 ++ tracePiece43 ++ tracePiece44 ++ tracePiece45 ++ tracePiece50 ++ tracePiece58 ++ tracePiece66

theorem traceData_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    traceData.map (readEntry z v) = package ((v.splice.markedPanel z).blocks) := by
  have eq : (v.splice.markedPanel z).blocks =
      ((((v.splice.markedPanel z).blocks).drop 0).take 23) ++
      ((((v.splice.markedPanel z).blocks).drop 23).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 25).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 27).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 29).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 31).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 33).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 34).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 35).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 37).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 39).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 41).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 42).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 43).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 44).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 45).take 5) ++
      ((((v.splice.markedPanel z).blocks).drop 50).take 8) ++
      ((((v.splice.markedPanel z).blocks).drop 58).take 8) ++
      ((((v.splice.markedPanel z).blocks).drop 66).take 5) := by code_refl
  rw [eq]
  simp only [traceData,List.map_append,pack_append,tracePiece0_checked ,tracePiece23_checked ,tracePiece25_checked ,tracePiece27_checked ,tracePiece29_checked ,tracePiece31_checked ,tracePiece33_checked ,tracePiece34_checked ,tracePiece35_checked ,tracePiece37_checked ,tracePiece39_checked ,tracePiece41_checked ,tracePiece42_checked ,tracePiece43_checked ,tracePiece44_checked ,tracePiece45_checked ,tracePiece50_checked ,tracePiece58_checked ,tracePiece66_checked]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeLayout

/- Erdos1020General/CodeSigns.lean -/
section FileCodeSigns
/-! The 130 optional scalar bounds refer only to eleven unchanged keys. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

open Dict

def keep : List Key :=
  [k0,k1,k4,k5,k6,k16,k17,k18,k19,k148,k164]

def ok (b : Bool) (qs : List Column) : Bool :=
  (priority b).all fun i => (rowAt qs i).all fun x => decide (x ∈ keep)

set_option maxHeartbeats 1500000 in
theorem chosen_base : ok false BulkWide.columns = true := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem chosen_star : ok true StarWide.columns = true := by decide +kernel

theorem kept {m : ℕ} (hm : ¬ m+1 ≤ 4) (z : Region) {i : ℕ}
    (hi : i ∈ priority (marked z)) {x : Key} (hx : x ∈ rowAt (order (m+1) z) i) :
    x ∈ keep := by
  have e : ok (marked z) (order (m+1) z) = true := by
    rw [order,ite_eq_right hm]
    cases marked z
    · exact chosen_base
    exact chosen_star
  rw [ok,List.all_eq_true] at e
  have f := e i hi
  rw [List.all_eq_true] at f
  exact of_decide_eq_true (f x hx)

theorem keep_eq {j : Key} (h : j ∈ keep) (v : Book n m r) :
    v.reduced.get j = v.get j := by
  simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · exact (show v.reduced.get k4 = 1*(1*(1*v.get k4)) by code_refl).trans (by simp)
  · exact (show v.reduced.get k5 = 1*(1*(1*v.get k5)) by code_refl).trans (by simp)
  · exact (show v.reduced.get k6 = 1*(1*(1*v.get k6)) by code_refl).trans (by simp)
  all_goals rfl

theorem column_eq (v : Book n m r) (hm : ¬ m+1 ≤ 4) {i : ℕ}
    (hi : i ∈ priority (marked z)) : v.reduced.column z i = v.column z i := by
  unfold Book.column
  congr 1
  apply List.map_congr_left
  intro j hj
  exact keep_eq (kept hm z hi hj) v

theorem flat_eq {f g : ℕ → List ℝ} (l : List ℕ) (h : ∀ i ∈ l, f i = g i) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h _ List.mem_cons_self,ih]
    exact fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem extra_eq (v : Book n m r) (hm : ¬ m+1 ≤ 4) :
    v.reduced.splice.extra z = v.extra z := by
  change v.reduced.extra z = _
  unfold Book.extra
  apply flat_eq
  intro i hi
  rw [Book.signPair,Book.signPair,column_eq v hm hi]

theorem margins_eq (v : Book n m r) :
    v.reduced.splice.margins z = v.margins z := by
  rw [Book.margins,Book.margins]
  split
  · rfl
  next h => rw [extra_eq v h]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeSigns

/- Erdos1020General/CodeProgram.lean -/
section FileCodeProgram
/-! Reconstruct the numerical row program and certify its full substitution and ordering. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

/-- A parameter and the value assigned to each primitive determine every code. -/
def run (s : Wire.Vars) (a : Wire.Area) (z : Region) (f : Key → ℝ) :=
  value (numeric s a z) (Entry.atPoint s a z f)

def coordinate (m : ℕ) (z : Region) (f : Key → ℝ) (i : ℕ) :=
  ((rowAt (order (m+1) z) i).map f).prod

def bounds (m r : ℕ) (z : Region) (f : Key → ℝ) :=
  if m+1 ≤ 4 then [] else
    (priority (marked z)).flatMap fun i =>
      let q := feeAt (fees (m+1) r z) i
      [q - coordinate m z f i,q + coordinate m z f i]

/-- Code for the six equations, scalar inequalities and packed lower triangles. -/
def program (m r : ℕ) (z : Region) (f : Key → ℝ) :=
  let t := run (Wire.source m r) (Wire.area m r) z f
  eqRows.map t ++ baseRows.map t ++
    (if marked z then traceRows.map t else []) ++ bounds m r z f ++
    baseData.map t ++ (if marked z then traceData.map t else [])

theorem eval_eq (p : Wire.Space n m r) (v : Book n m r) :
    run (Wire.source m r) (Wire.area m r) z v.get = readEntry z v.reduced := by
  rw [run,readEntry,scalars p,entries p]

theorem bound_eq (v : Book n m r) :
    bounds m r z v.get = (v.margins z).scalars ∧ (v.margins z).blocks = [] := by
  rw [Book.margins,bounds]
  split <;> exact ⟨rfl,rfl⟩

theorem program_eq (p : Wire.Space n m r) (v : Book n m r) :
    program m r z v.get = v.reduced.rows z := by
  simp only [program]
  rw [eval_eq p v,eqRows_checked,baseRows_checked,traceRows_checked,baseData_checked,
      traceData_checked,(bound_eq (z := z) v).1,Book.rows,Book.panel,Panel.rows,margins_eq]
  have e := (bound_eq (z := z) v).2
  split <;> simp only [Panel.add,e,List.append_nil,pack_append,List.append_assoc]

open Certificate

/-- This predicate has no unreduced lookups or families. -/
def Matches (m r : ℕ) (z : Region) (a : ArrayAt m z) :=
  ∀ f : Key → ℝ, Align (readAt (scores a (fun i => coordinate m z f i.val))) 0
    (program m r z f)

theorem Matches.agreement {a : ArrayAt m z} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (h : Matches m r z a) : ArithmeticAgreement m r z a := by
  intro v
  have t := h v.get
  rw [program_eq (show Wire.Space ((m+1)*r-1) m r from ⟨hm,hr,rfl⟩) v] at t
  exact t

theorem Matches.numeric {a : ArrayAt m z} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (h : Matches m r z a) (d : SignData m r z a) : Numeric z (m+1) r :=
  ⟨a,h.agreement hm hr,⟨d⟩⟩

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeProgram

/- Erdos1020General/CodePolynomial.lean -/
section FileCodePolynomial
/-! Expand the arithmetic syntax as a list of priced monomials. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

/-- Terms are kept separate, even when two contributions cancel. -/
abbrev Poly := List (Column × ℝ)

def word (f : Key → ℝ) (w : Column) := (w.map f).prod

theorem word_append (f : Key → ℝ) (w t : Column) :
    word f (w++t) = word f w * word f t := by
  simp only [word,List.map_append,List.prod_append]

theorem word_perm {w t : Column} (f : Key → ℝ) (h : w.Perm t) :
    word f w = word f t := (h.map f).prod_eq

namespace Poly

def val (f : Key → ℝ) (p : Poly) :=
  (p.map fun (w,b) => b * word f w).sum

def const (c : ℝ) : Poly := [([],c)]

def scalar (a : ℝ) (p : Poly) : Poly :=
  p.map fun (w,b) => (w,a*b)

def prod (p q : Poly) : Poly :=
  p.flatMap fun (u,a) => q.map fun (w,b) => (u++w,a*b)

def power (p : Poly) : ℕ → Poly
  | 0 => const 1
  | d+1 => prod (power p d) p

variable (f : Key → ℝ) (a : ℝ) (p q : Poly)

theorem val_const : val f (const a) = a := by simp [val,word,const]

theorem val_scalar : val f (scalar a p) = a * val f p := by
  induction p with
  | nil => simp [val,scalar]
  | cons h t ih =>
    rcases h with ⟨w,b⟩
    simp only [val,scalar,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add,mul_assoc]

theorem val_append : val f (p++q) = val f p + val f q := by
  simp only [val,List.map_append,List.sum_append]

theorem val_row (u : Column) :
    val f (q.map fun (w,b) => (u++w,a*b)) = (a * word f u) * val f q := by
  induction q with
  | nil => simp [val]
  | cons h t ih =>
    rcases h with ⟨w,b⟩
    simp only [val,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add,word_append]
    ring

theorem val_prod : val f (prod p q) = val f p * val f q := by
  induction p with
  | nil => simp [val,prod]
  | cons h t ih =>
    rcases h with ⟨w,b⟩
    rw [show prod ((w,b)::t) q =
      (q.map fun (s,c) => (w++s,b*c)) ++ prod t q from rfl, val_append,val_row,ih]
    simp only [val,List.map_cons,List.sum_cons,add_mul]

theorem val_power (d : ℕ) : val f (power p d) = (val f p)^d := by
  induction d with
  | zero => rw [power,val_const,pow_zero]
  | succ d ih => rw [power,val_prod,ih,pow_succ]

end Poly

/-- All denominators in the checked code are scalar. Use the zero assignment to
read them. A later support proof verifies this choice for every division. -/
def expand {K : Type} (s : Scalar → ℝ) (v : K → Poly) : Term K → Poly
  | .atom x => v x
  | .arg a => Poly.const (s a)
  | .zero => Poly.const 0
  | .one => Poly.const 1
  | .nat n => Poly.const n
  | .add a b => expand s v a ++ expand s v b
  | .sub a b => expand s v a ++ Poly.scalar (-1) (expand s v b)
  | .mul a b => Poly.prod (expand s v a) (expand s v b)
  | .neg a => Poly.scalar (-1) (expand s v a)
  | .pow a d => Poly.power (expand s v a) d
  | .div a b => Poly.scalar (Poly.val (fun _ => 0) (expand s v b))⁻¹ (expand s v a)

def letter (x : Key) : Poly := [([x],1)]

def replace (s : Scalar → ℝ) (a : Entry) := expand s letter a.expr

def expanded (s : Scalar → ℝ) (a : Term Entry) := expand s (replace s) a

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodePolynomial

/- Erdos1020General/CodeMask.lean -/
section FileCodeMask
/-! Check unions and products of sets of occurring monomials. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

/-- A mask names a collection of monomials. Slot zero is the constant. -/
structure Basis where
  col : ℕ → Column
  nil : col 0 = []

namespace Basis
variable {D : Basis} {a b c d t : ℕ} {u w : Column}

def Has (D : Basis) (a : ℕ) (u : Column) :=
  ∃ i, a.testBit i = true ∧ u.Perm (D.col i)

theorem one_iff : D.Has 1 u ↔ u = [] := by
  simp [Has,Nat.testBit_one_eq_true_iff_self_eq_zero,D.nil]

theorem single_iff : D.Has (2^i) u ↔ u.Perm (D.col i) := by
  simp only [Has,Nat.testBit_two_pow,decide_eq_true_eq]
  simp

theorem union_iff : D.Has (a ||| b) u ↔ D.Has a u ∨ D.Has b u := by
  simp only [Has,Nat.testBit_or,Bool.or_eq_true,or_and_right,exists_or]

theorem Has.weaken (e : D.Has a u) (h : a &&& b = a) : D.Has b u := by
  obtain ⟨i,p,q⟩ := e
  have v := congrArg (fun t : ℕ => t.testBit i) h
  simp only [Nat.testBit_and,p,Bool.true_and] at v
  exact ⟨i,v,q⟩

def Times (D : Basis) (a b c : ℕ) :=
  ∀ ⦃u w : Column⦄, D.Has a u → D.Has b w → D.Has c (u ++ w)

theorem Times.pair (h : (D.col i ++ D.col j).Perm (D.col k)) :
    D.Times (2^i) (2^j) (2^k) := by
  intro u w l r
  exact single_iff.mpr (((single_iff.mp l).append (single_iff.mp r)).trans h)

theorem Times.flip (h : D.Times a b c) : D.Times b a c := by
  intro u w l r
  obtain ⟨i,p,q⟩ := h r l
  exact ⟨i,p,List.perm_append_comm.trans q⟩

theorem Times.left (h : D.Times a t c) (g : D.Times b t d) :
    D.Times (a ||| b) t (c ||| d) := by
  intro u w l r
  apply union_iff.mpr
  rcases union_iff.mp l with e|e
  · exact Or.inl (h e r)
  exact Or.inr (g e r)

theorem Times.right (h : D.Times t a c) (g : D.Times t b d) :
    D.Times t (a ||| b) (c ||| d) := (h.flip.left g.flip).flip

theorem Times.unit (a : ℕ) : D.Times 1 a a := by
  intro u w l r
  rw [one_iff.mp l,List.nil_append]
  exact r

def Fits (D : Basis) (a : ℕ) (p : Poly) :=
  ∀ e ∈ p, D.Has a e.1

variable {p q : Poly}

theorem Fits.const (x : ℝ) : D.Fits 1 (Poly.const x) := by
  simp [Fits,Poly.const,one_iff]

theorem Fits.scalar (h : D.Fits a p) (x : ℝ) : D.Fits a (Poly.scalar x p) := by
  intro e he
  obtain ⟨⟨w,c⟩,hp,rfl⟩ := List.mem_map.mp he
  exact h (w,c) hp

theorem Fits.sum (h : D.Fits a p) (g : D.Fits b q) :
    D.Fits (a ||| b) (p ++ q) := by
  intro e he
  exact union_iff.mpr ((List.mem_append.mp he).imp (h e) (g e))

theorem Fits.prod (h : D.Fits a p) (g : D.Fits b q) (e : D.Times a b c) :
    D.Fits c (Poly.prod p q) := by
  intro t ht
  obtain ⟨⟨u,x⟩,hp,hw⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨w,y⟩,hq,rfl⟩ := List.mem_map.mp hw
  exact e (h _ hp) (g _ hq)

theorem Fits.constant (h : D.Fits 1 p) (f g : Key → ℝ) :
    Poly.val f p = Poly.val g p := by
  unfold Poly.val
  congr 1
  apply List.map_congr_left
  rintro ⟨u,x⟩ hx
  have e : u = [] := one_iff.mp (h _ hx)
  rw [e]
  rfl

theorem Fits.square (h : D.Fits a p) (e : D.Times a a c) :
    D.Fits c (Poly.power p 2) :=
  ((Fits.const 1).prod h (.unit a)).prod h e

theorem Fits.cube (h : D.Fits a p) (e : D.Times a a b) (v : D.Times b a c) :
    D.Fits c (Poly.power p 3) := (h.square e).prod h v

end Basis

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeMask

/- Erdos1020General/CodeWithin.lean -/
section FileCodeWithin
/-! Rules for certifying the columns and divisions of each arithmetic expression. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

/-- The two uses are the primitive coordinates and the original lookups. -/
structure Meaning (K : Type) where
  read : (Scalar → ℝ) → (Key → ℝ) → K → ℝ
  code : (Scalar → ℝ) → K → Poly

def prim : Meaning Key := ⟨fun _ f => f, fun _ => letter⟩

def outer : Meaning Entry := ⟨fun s f e => value s f e.expr, replace⟩

variable {K : Type} {D : Basis} {V : Meaning K} {a b : Term K}

structure Within (D : Basis) (V : Meaning K) (a : Term K) (i : ℕ) : Prop where
  ok : ∀ s f, Poly.val f (expand s (V.code s) a) = value s (V.read s f) a
  span : ∀ s, D.Fits i (expand s (V.code s) a)

namespace Within

theorem primitive (x : Key) (h : D.col i = [x]) :
    Within D prim (.atom x) (2^i) := by
  constructor
  · intro s f
    simp [expand,value,prim,letter,Poly.val,word]
  · intro s e he
    simp only [prim,expand,letter,List.mem_singleton] at he
    rw [he,Basis.single_iff,h]

theorem lookup (e : Entry) (h : Within D prim e.expr i) :
    Within D outer (.atom e) i := ⟨h.ok,h.span⟩

theorem arg (u : Scalar) : Within D V (.arg u) 1 :=
  ⟨fun _ _ => Poly.val_const _ _, fun _ => .const _⟩

theorem zero : Within D V .zero 1 :=
  ⟨fun _ _ => Poly.val_const _ _, fun _ => .const _⟩

theorem one : Within D V .one 1 :=
  ⟨fun _ _ => Poly.val_const _ _, fun _ => .const _⟩

theorem nat (d : ℕ) : Within D V (.nat d) 1 :=
  ⟨fun _ _ => Poly.val_const _ _, fun _ => .const _⟩

theorem add (h : Within D V a i) (g : Within D V b j) :
    Within D V (.add a b) (i ||| j) := by
  refine ⟨?_,fun s => (h.span s).sum (g.span s)⟩
  intro s f
  rw [expand,value,Poly.val_append,h.ok,g.ok]

theorem sub (h : Within D V a i) (g : Within D V b j) :
    Within D V (.sub a b) (i ||| j) := by
  refine ⟨?_,fun s => (h.span s).sum ((g.span s).scalar _)⟩
  intro s f
  rw [expand,value,Poly.val_append,Poly.val_scalar,h.ok,g.ok,neg_one_mul,sub_eq_add_neg]

theorem neg (h : Within D V a i) : Within D V (.neg a) i := by
  refine ⟨?_,fun s => (h.span s).scalar _⟩
  intro s f
  rw [expand,value,Poly.val_scalar,h.ok,neg_one_mul]

theorem mul (h : Within D V a i) (g : Within D V b j) (t : D.Times i j k) :
    Within D V (.mul a b) k := by
  refine ⟨?_,fun s => (h.span s).prod (g.span s) t⟩
  intro s f
  rw [expand,value,Poly.val_prod,h.ok,g.ok]

theorem lmul (h : Within D V a 1) (g : Within D V b j) :
    Within D V (.mul a b) j := h.mul g (.unit j)

theorem rmul (h : Within D V a i) (g : Within D V b 1) :
    Within D V (.mul a b) i := h.mul g (Basis.Times.unit i).flip

theorem div (h : Within D V a i) (g : Within D V b 1) : Within D V (.div a b) i := by
  refine ⟨?_,fun s => (h.span s).scalar _⟩
  intro s f
  rw [expand,value,Poly.val_scalar,(g.span s).constant _ f,h.ok,g.ok,div_eq_mul_inv,mul_comm]

theorem square (h : Within D V a i) (t : D.Times i i k) :
    Within D V (.pow a 2) k := by
  refine ⟨?_,fun s => (h.span s).square t⟩
  intro s f
  rw [expand,value,Poly.val_power,h.ok]

theorem cube (h : Within D V a i) (t : D.Times i i j) (v : D.Times j i k) :
    Within D V (.pow a 3) k := by
  refine ⟨?_,fun s => (h.span s).cube t v⟩
  intro s f
  rw [expand,value,Poly.val_power,h.ok]

theorem pow (h : Within D V a 1) (d : ℕ) : Within D V (.pow a d) 1 := by
  constructor
  · intro s f
    rw [expand,value,Poly.val_power,h.ok]
  intro s
  rw [expand]
  induction d with
  | zero => exact .const 1
  | succ d ih => exact ih.prod (h.span s) (.unit 1)

theorem widen (h : Within D V a i) (e : i &&& j = i) : Within D V a j := by
  refine ⟨h.ok,?_⟩
  exact fun s x hx => (h.span s x hx).weaken e

end Within

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeWithin

/- Erdos1020General/CodePosition.lean -/
section FileCodePosition
/-! Relate sets of checked products to the four stored column orders. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

namespace Basis
variable {D : Basis} {u : Column} {xs : List Column} {b : ℕ}

def total : List ℕ → ℕ
  | [] => 0
  | i::t => 2^i ||| total t

theorem bit_total (l : List ℕ) (i : ℕ) :
    (total l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [total]
  | cons j l ih =>
    rw [total,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      ih,List.mem_cons,eq_comm (a := j)]

def Enumerates (D : Basis) (b : ℕ) (xs : List Column) :=
  ∀ ⦃u : Column⦄, D.Has b u → ∃ w ∈ xs, u.Perm w

theorem enumerates (l : List ℕ) (size : total l = b) (cells : l.map D.col = xs) :
    D.Enumerates b xs := by
  intro u h
  rw [← size] at h
  obtain ⟨i,p,g⟩ := h
  rw [← cells]
  exact ⟨D.col i,List.mem_map_of_mem ((bit_total _ _).mp p),g⟩

theorem Enumerates.below {a : ℕ} (p : D.Enumerates b xs) (e : a &&& b = a) :
    D.Enumerates a xs := fun _ h => p (h.weaken e)

/-- Used only with concrete indices. The equality test checks the full list
of factors including all repetitions. -/
theorem merge (D : Basis) (i j k : ℕ)
    (h : decide ((D.col i ++ D.col j).Perm (D.col k)) = true) :
    D.Times (2^i) (2^j) (2^k) := Times.pair (of_decide_eq_true h)

end Basis

def basicMask : ℕ := 2^602-1
def markedMask : ℕ := 2^1891-1

theorem mask_extension : basicMask &&& markedMask = basicMask := by decide +kernel

/-- All expansions in the group have the claimed values and support. -/
def Scanned (D : Basis) (b : ℕ) (ts : List (Term Entry)) :=
  ∀ x ∈ ts, Within D outer x b

namespace Scanned
variable {D : Basis} {a b : ℕ} {l t : List (Term Entry)}

theorem nil (D : Basis) (a : ℕ) : Scanned D a [] := by simp [Scanned]

theorem cons (D : Basis) (b a : ℕ) (x : Term Entry) (t : List (Term Entry))
    (h : Within D outer x a) (e : a &&& b = a) (g : Scanned D b t) :
    Scanned D b (x::t) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|u
  · exact h.widen e
  exact g _ u

theorem append (h : Scanned D b l) (g : Scanned D b t) :
    Scanned D b (l++t) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (g x)

end Scanned

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodePosition
