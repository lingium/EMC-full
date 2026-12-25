module

public import Vendor.Erdos1020General.Group45TapeOut08
public import Vendor.Erdos1020General.Group39SymbolOrder
public import Vendor.Erdos1020General.Group40SymbolScalars

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/TapeOut11.lean -/
section FileTapeOut11
/-! Check the output expressions against the original terms in order. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

def tracePiece39Out : List Step := [
  (.div (.add (.atom (.ref 101 22)) (.atom (.ref 101 22))) (.nat 2)), (.div (.add (.sub (.atom (.ref 107 28)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 48))) (.mul (.atom (.ref 143 32)) (.atom (.ref 107 32)))))) (.sub (.atom (.ref 107 27)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 49))) (.mul (.atom (.ref 143 32)) (.atom (.ref 107 31))))))) (.nat 2)), (.div (.add (.atom (.ref 101 23)) (.atom (.ref 101 23))) (.nat 2)),
  (.div (.add (.sub (.atom (.ref 123 38)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 51))) (.mul (.atom (.ref 143 32)) (.atom (.ref 123 51)))))) (.sub (.atom (.ref 123 37)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 52))) (.mul (.atom (.ref 143 32)) (.atom (.ref 123 50))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 116 57)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 53))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 116 57)) (.atom (.ref 138 10))))))) (.sub (.mul (.atom (.ref 116 58)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 54))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 116 58)) (.atom (.ref 138 10)))))))) (.nat 2)), (.div (.add (.atom (.ref 101 24)) (.atom (.ref 101 24))) (.nat 2)),
  (.div (.add (.sub (.atom (.ref 123 40)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 56))) (.mul (.atom (.ref 143 32)) (.atom (.ref 123 53)))))) (.sub (.atom (.ref 123 39)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 57))) (.mul (.atom (.ref 143 32)) (.atom (.ref 123 52))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 116 59)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 58))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 116 59)) (.atom (.ref 138 10))))))) (.sub (.mul (.atom (.ref 116 60)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 59))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 116 60)) (.atom (.ref 138 10)))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 142 11)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 60))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 142 11)) (.atom (.ref 138 10))))))) (.sub (.mul (.atom (.ref 142 12)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 108 61))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 142 12)) (.atom (.ref 138 10)))))))) (.nat 2)),
  (.div (.add (.atom (.ref 101 25)) (.atom (.ref 101 25))) (.nat 2)), (.div (.add (.sub (.atom (.ref 123 42)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 0))) (.mul (.atom (.ref 143 32)) (.atom (.ref 123 55)))))) (.sub (.atom (.ref 123 41)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 1))) (.mul (.atom (.ref 143 32)) (.atom (.ref 123 54))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 116 63)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 2))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 116 63)) (.atom (.ref 138 10))))))) (.sub (.mul (.atom (.ref 115 0)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 3))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 115 0)) (.atom (.ref 138 10)))))))) (.nat 2)),
  (.div (.add (.sub (.mul (.atom (.ref 141 20)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 4))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 20)) (.atom (.ref 138 10))))))) (.sub (.mul (.atom (.ref 141 21)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 5))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 21)) (.atom (.ref 138 10)))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 141 22)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 6))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 22)) (.atom (.ref 138 10))))))) (.sub (.mul (.atom (.ref 141 23)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 7))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 23)) (.atom (.ref 138 10)))))))) (.nat 2)), (.div (.add (.atom (.ref 101 26)) (.atom (.ref 101 26))) (.nat 2)),
  (.div (.add (.sub (.atom (.ref 123 44)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 9))) (.mul (.atom (.ref 143 32)) (.atom (.ref 123 57)))))) (.sub (.atom (.ref 123 43)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 10))) (.mul (.atom (.ref 143 32)) (.atom (.ref 123 56))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 115 1)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 11))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 115 1)) (.atom (.ref 138 10))))))) (.sub (.mul (.atom (.ref 115 2)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 12))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 115 2)) (.atom (.ref 138 10)))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 141 28)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 13))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 28)) (.atom (.ref 138 10))))))) (.sub (.mul (.atom (.ref 141 29)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 14))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 29)) (.atom (.ref 138 10)))))))) (.nat 2)),
  (.div (.add (.sub (.mul (.atom (.ref 141 30)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 15))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 30)) (.atom (.ref 138 10))))))) (.sub (.mul (.atom (.ref 141 31)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 16))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 31)) (.atom (.ref 138 10)))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 141 34)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 17))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 34)) (.atom (.ref 138 10))))))) (.sub (.mul (.atom (.ref 141 35)) (.atom (.ref 138 14))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 18))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 35)) (.atom (.ref 138 10)))))))) (.nat 2)), (.div (.add (.atom (.ref 101 27)) (.atom (.ref 101 27))) (.nat 2)),
  (.div (.add (.atom (.ref 107 54)) (.atom (.ref 107 54))) (.nat 2)), (.div (.add (.sub (.atom (.ref 107 29)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 20))) (.mul (.atom (.ref 143 32)) (.atom (.ref 107 33)))))) (.sub (.atom (.ref 107 30)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 21))) (.mul (.atom (.ref 143 32)) (.atom (.ref 107 34))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 142 7)) (.atom (.ref 138 12))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 19))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 142 7)) (.atom (.ref 138 8))))))) (.sub (.mul (.atom (.ref 142 6)) (.atom (.ref 138 12))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 20))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 142 6)) (.atom (.ref 138 8)))))))) (.nat 2)),
  (.div (.add (.sub (.mul (.atom (.ref 142 10)) (.atom (.ref 138 12))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 21))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 142 10)) (.atom (.ref 138 8))))))) (.sub (.mul (.atom (.ref 142 9)) (.atom (.ref 138 12))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 22))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 142 9)) (.atom (.ref 138 8)))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 141 19)) (.atom (.ref 138 12))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 23))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 19)) (.atom (.ref 138 8))))))) (.sub (.mul (.atom (.ref 141 18)) (.atom (.ref 138 12))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 24))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 18)) (.atom (.ref 138 8)))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 147 10)) (.atom (.ref 138 12))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 25))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 147 10)) (.atom (.ref 138 8))))))) (.sub (.mul (.atom (.ref 141 27)) (.atom (.ref 138 12))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 26))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 27)) (.atom (.ref 138 8)))))))) (.nat 2)),
  (.div (.add (.atom (.ref 107 55)) (.atom (.ref 107 55))) (.nat 2)), (.div (.add (.atom (.ref 107 56)) (.atom (.ref 107 56))) (.nat 2)), (.div (.add (.sub (.atom (.ref 107 44)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 36))) (.mul (.atom (.ref 143 32)) (.atom (.ref 107 46)))))) (.sub (.atom (.ref 107 43)) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 107 35))) (.mul (.atom (.ref 143 32)) (.atom (.ref 107 45))))))) (.nat 2)),
  (.div (.add (.sub (.mul (.atom (.ref 142 7)) (.atom (.ref 138 28))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 35))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 142 7)) (.atom (.ref 138 27))))))) (.sub (.mul (.atom (.ref 142 6)) (.atom (.ref 138 28))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 36))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 142 6)) (.atom (.ref 138 27)))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 142 10)) (.atom (.ref 138 28))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 37))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 142 10)) (.atom (.ref 138 27))))))) (.sub (.mul (.atom (.ref 142 9)) (.atom (.ref 138 28))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 38))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 142 9)) (.atom (.ref 138 27)))))))) (.nat 2)), (.div (.add (.sub (.mul (.atom (.ref 141 19)) (.atom (.ref 138 28))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 39))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 19)) (.atom (.ref 138 27))))))) (.sub (.mul (.atom (.ref 141 18)) (.atom (.ref 138 28))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 40))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 18)) (.atom (.ref 138 27)))))))) (.nat 2)),
  (.div (.add (.sub (.mul (.atom (.ref 147 10)) (.atom (.ref 138 28))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 41))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 147 10)) (.atom (.ref 138 27))))))) (.sub (.mul (.atom (.ref 141 27)) (.atom (.ref 138 28))) (.mul (.atom (.ref 142 30)) (.add (.mul (.atom (.ref 127 39)) (.atom (.ref 114 42))) (.mul (.atom (.ref 143 32)) (.mul (.atom (.ref 141 27)) (.atom (.ref 138 27)))))))) (.nat 2)), (.div (.add (.atom (.ref 107 57)) (.atom (.ref 107 57))) (.nat 2)), (.div (.add (.atom (.ref 107 58)) (.atom (.ref 107 58))) (.nat 2)),
  (.div (.add (.atom (.ref 95 46)) (.atom (.ref 95 46))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 54)) (.atom (.ref 102 51))) (.mul (.atom (.ref 116 55)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.atom (.ref 94 22)) (.atom (.ref 94 22))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 16)) (.atom (.ref 102 51))) (.mul (.atom (.ref 109 17)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 18)) (.atom (.ref 102 51))) (.mul (.atom (.ref 109 19)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.atom (.ref 94 23)) (.atom (.ref 94 23))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 6)) (.atom (.ref 102 51))) (.mul (.atom (.ref 142 7)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 57)) (.atom (.ref 102 51))) (.mul (.atom (.ref 116 58)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 21)) (.atom (.ref 102 51))) (.mul (.atom (.ref 109 22)) (.atom (.ref 102 51)))) (.nat 2)),
  (.div (.add (.atom (.ref 94 24)) (.atom (.ref 94 24))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 9)) (.atom (.ref 102 51))) (.mul (.atom (.ref 142 10)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 59)) (.atom (.ref 102 51))) (.mul (.atom (.ref 116 60)) (.atom (.ref 102 51)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 23)) (.atom (.ref 102 51))) (.mul (.atom (.ref 109 24)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 11)) (.atom (.ref 102 51))) (.mul (.atom (.ref 142 12)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.atom (.ref 94 25)) (.atom (.ref 94 25))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 11)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 12)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 61)) (.atom (.ref 102 51))) (.mul (.atom (.ref 116 62)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 25)) (.atom (.ref 102 51))) (.mul (.atom (.ref 109 26)) (.atom (.ref 102 51)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 13)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 14)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 15)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 16)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.atom (.ref 94 26)) (.atom (.ref 94 26))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 18)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 19)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 63)) (.atom (.ref 102 51))) (.mul (.atom (.ref 115 0)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 27)) (.atom (.ref 102 51))) (.mul (.atom (.ref 109 28)) (.atom (.ref 102 51)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 20)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 21)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 22)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 23)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 24)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 25)) (.atom (.ref 102 51)))) (.nat 2)),
  (.div (.add (.atom (.ref 94 27)) (.atom (.ref 94 27))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 27)) (.atom (.ref 102 51))) (.mul (.atom (.ref 147 10)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 115 1)) (.atom (.ref 102 51))) (.mul (.atom (.ref 115 2)) (.atom (.ref 102 51)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 29)) (.atom (.ref 102 51))) (.mul (.atom (.ref 109 30)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 28)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 29)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 30)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 31)) (.atom (.ref 102 51)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 32)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 33)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 34)) (.atom (.ref 102 51))) (.mul (.atom (.ref 141 35)) (.atom (.ref 102 51)))) (.nat 2)), (.div (.add (.atom (.ref 94 28)) (.atom (.ref 94 28))) (.nat 2)),
  (.div (.add (.atom (.ref 107 59)) (.atom (.ref 107 59))) (.nat 2)), (.div (.add (.atom (.ref 107 60)) (.atom (.ref 107 61))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 114 50))) (.mul (.atom (.ref 109 16)) (.atom (.ref 114 50)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 114 50))) (.mul (.atom (.ref 142 6)) (.atom (.ref 114 50)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 114 50))) (.mul (.atom (.ref 142 9)) (.atom (.ref 114 50)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 114 50))) (.mul (.atom (.ref 141 11)) (.atom (.ref 114 50)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 114 50))) (.mul (.atom (.ref 141 18)) (.atom (.ref 114 50)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 114 50))) (.mul (.atom (.ref 141 27)) (.atom (.ref 114 50)))) (.nat 2)), (.atom (.ref 101 28)),
  (.div (.add (.atom (.ref 107 61)) (.atom (.ref 107 60))) (.nat 2)), (.div (.add (.atom (.ref 107 63)) (.atom (.ref 107 63))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 19)) (.atom (.ref 114 50))) (.mul (.atom (.ref 109 18)) (.atom (.ref 114 50)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.ref 114 50))) (.mul (.atom (.ref 116 57)) (.atom (.ref 114 50)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 60)) (.atom (.ref 114 50))) (.mul (.atom (.ref 116 59)) (.atom (.ref 114 50)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 62)) (.atom (.ref 114 50))) (.mul (.atom (.ref 116 61)) (.atom (.ref 114 50)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 115 0)) (.atom (.ref 114 50))) (.mul (.atom (.ref 116 63)) (.atom (.ref 114 50)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 115 2)) (.atom (.ref 114 50))) (.mul (.atom (.ref 115 1)) (.atom (.ref 114 50)))) (.nat 2)), (.div (.add (.atom (.ref 106 0)) (.atom (.ref 106 1))) (.nat 2)),
  (.div (.add (.atom (.ref 106 2)) (.atom (.ref 106 2))) (.nat 2)), (.div (.add (.atom (.ref 106 3)) (.atom (.ref 106 3))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 114 52))) (.mul (.atom (.ref 116 54)) (.atom (.ref 114 52)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 114 52))) (.mul (.atom (.ref 109 16)) (.atom (.ref 114 52)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 114 52))) (.mul (.atom (.ref 142 6)) (.atom (.ref 114 52)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 114 52))) (.mul (.atom (.ref 142 9)) (.atom (.ref 114 52)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 114 52))) (.mul (.atom (.ref 141 11)) (.atom (.ref 114 52)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 114 52))) (.mul (.atom (.ref 141 18)) (.atom (.ref 114 52)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 114 52))) (.mul (.atom (.ref 141 27)) (.atom (.ref 114 52)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 4)) (.atom (.ref 106 4))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 114 53))) (.mul (.atom (.ref 116 54)) (.atom (.ref 114 53)))) (.nat 2)), (.div (.add (.atom (.ref 114 54)) (.atom (.ref 114 54))) (.nat 2)),
  (.atom (.ref 101 28)), (.div (.add (.atom (.ref 106 1)) (.atom (.ref 106 0))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 114 51))) (.mul (.atom (.ref 109 16)) (.atom (.ref 114 51)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 114 51))) (.mul (.atom (.ref 142 6)) (.atom (.ref 114 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 114 51))) (.mul (.atom (.ref 142 9)) (.atom (.ref 114 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 114 51))) (.mul (.atom (.ref 141 11)) (.atom (.ref 114 51)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 114 51))) (.mul (.atom (.ref 141 18)) (.atom (.ref 114 51)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 114 51))) (.mul (.atom (.ref 141 27)) (.atom (.ref 114 51)))) (.nat 2)), (.div (.add (.atom (.ref 106 5)) (.atom (.ref 106 5))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 114 55))) (.mul (.atom (.ref 116 54)) (.atom (.ref 114 55)))) (.nat 2)), (.div (.add (.atom (.ref 114 56)) (.atom (.ref 114 56))) (.nat 2)), (.div (.add (.atom (.ref 114 57)) (.atom (.ref 114 57))) (.nat 2)),
  (.div (.add (.atom (.ref 109 3)) (.atom (.ref 109 3))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 116 38))) (.mul (.atom (.ref 116 54)) (.atom (.ref 116 38)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 116 38))) (.mul (.atom (.ref 109 16)) (.atom (.ref 116 38)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 116 38))) (.mul (.atom (.ref 142 6)) (.atom (.ref 116 38)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 116 38))) (.mul (.atom (.ref 142 9)) (.atom (.ref 116 38)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 116 38))) (.mul (.atom (.ref 141 11)) (.atom (.ref 116 38)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 116 38))) (.mul (.atom (.ref 141 18)) (.atom (.ref 116 38)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 116 38))) (.mul (.atom (.ref 141 27)) (.atom (.ref 116 38)))) (.nat 2)), (.div (.add (.atom (.ref 114 58)) (.atom (.ref 114 58))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 122 7))) (.mul (.atom (.ref 116 54)) (.atom (.ref 122 7)))) (.nat 2)), (.div (.add (.atom (.ref 122 8)) (.atom (.ref 122 8))) (.nat 2)), (.div (.add (.atom (.ref 122 9)) (.atom (.ref 122 9))) (.nat 2)),
  (.div (.add (.atom (.ref 122 10)) (.atom (.ref 122 10))) (.nat 2)), (.div (.add (.atom (.ref 109 4)) (.atom (.ref 109 4))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 116 39))) (.mul (.atom (.ref 116 54)) (.atom (.ref 116 39)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 116 39))) (.mul (.atom (.ref 109 16)) (.atom (.ref 116 39)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 116 39))) (.mul (.atom (.ref 142 6)) (.atom (.ref 116 39)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 116 39))) (.mul (.atom (.ref 142 9)) (.atom (.ref 116 39)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 116 39))) (.mul (.atom (.ref 141 11)) (.atom (.ref 116 39)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 116 39))) (.mul (.atom (.ref 141 18)) (.atom (.ref 116 39)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 116 39))) (.mul (.atom (.ref 141 27)) (.atom (.ref 116 39)))) (.nat 2)),
  (.div (.add (.atom (.ref 114 59)) (.atom (.ref 114 59))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 122 11))) (.mul (.atom (.ref 116 54)) (.atom (.ref 122 11)))) (.nat 2)), (.div (.add (.atom (.ref 122 12)) (.atom (.ref 122 12))) (.nat 2)),
  (.div (.add (.atom (.ref 122 13)) (.atom (.ref 122 13))) (.nat 2)), (.div (.add (.atom (.ref 122 14)) (.atom (.ref 122 14))) (.nat 2)), (.div (.add (.atom (.ref 122 15)) (.atom (.ref 122 15))) (.nat 2))]

theorem tracePiece39Out_ok : run syntaxOps syntaxTable tracePiece39Out =
    tracePiece39.map unroll := by code_refl

def tracePiece41Out : List Step := [
  (.div (.add (.atom (.ref 114 60)) (.atom (.ref 114 60))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 54)) (.atom (.ref 130 33))) (.mul (.atom (.ref 116 55)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.atom (.ref 106 6)) (.atom (.ref 106 6))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 16)) (.atom (.ref 130 33))) (.mul (.atom (.ref 109 17)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 18)) (.atom (.ref 130 33))) (.mul (.atom (.ref 109 19)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.atom (.ref 101 29)) (.atom (.ref 101 29))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 6)) (.atom (.ref 130 33))) (.mul (.atom (.ref 142 7)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 57)) (.atom (.ref 130 33))) (.mul (.atom (.ref 116 58)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 21)) (.atom (.ref 130 33))) (.mul (.atom (.ref 109 22)) (.atom (.ref 130 33)))) (.nat 2)),
  (.div (.add (.atom (.ref 114 61)) (.atom (.ref 114 61))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 9)) (.atom (.ref 130 33))) (.mul (.atom (.ref 142 10)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 59)) (.atom (.ref 130 33))) (.mul (.atom (.ref 116 60)) (.atom (.ref 130 33)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 23)) (.atom (.ref 130 33))) (.mul (.atom (.ref 109 24)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 11)) (.atom (.ref 130 33))) (.mul (.atom (.ref 142 12)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.atom (.ref 114 62)) (.atom (.ref 114 62))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 11)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 12)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 61)) (.atom (.ref 130 33))) (.mul (.atom (.ref 116 62)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 25)) (.atom (.ref 130 33))) (.mul (.atom (.ref 109 26)) (.atom (.ref 130 33)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 13)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 14)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 15)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 16)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.atom (.ref 114 63)) (.atom (.ref 114 63))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 18)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 19)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 63)) (.atom (.ref 130 33))) (.mul (.atom (.ref 115 0)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 27)) (.atom (.ref 130 33))) (.mul (.atom (.ref 109 28)) (.atom (.ref 130 33)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 20)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 21)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 22)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 23)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 24)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 25)) (.atom (.ref 130 33)))) (.nat 2)),
  (.div (.add (.atom (.ref 113 0)) (.atom (.ref 113 0))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 27)) (.atom (.ref 130 33))) (.mul (.atom (.ref 147 10)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 115 1)) (.atom (.ref 130 33))) (.mul (.atom (.ref 115 2)) (.atom (.ref 130 33)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 29)) (.atom (.ref 130 33))) (.mul (.atom (.ref 109 30)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 28)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 29)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 30)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 31)) (.atom (.ref 130 33)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 32)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 33)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 34)) (.atom (.ref 130 33))) (.mul (.atom (.ref 141 35)) (.atom (.ref 130 33)))) (.nat 2)), (.div (.add (.atom (.ref 113 1)) (.atom (.ref 113 1))) (.nat 2)),
  (.div (.add (.atom (.ref 94 29)) (.atom (.ref 94 29))) (.nat 2)), (.div (.add (.atom (.ref 94 30)) (.atom (.ref 94 31))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 105 12))) (.mul (.atom (.ref 109 16)) (.atom (.ref 105 12)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 105 12))) (.mul (.atom (.ref 142 6)) (.atom (.ref 105 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 105 12))) (.mul (.atom (.ref 142 9)) (.atom (.ref 105 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 105 12))) (.mul (.atom (.ref 141 11)) (.atom (.ref 105 12)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 105 12))) (.mul (.atom (.ref 141 18)) (.atom (.ref 105 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 105 12))) (.mul (.atom (.ref 141 27)) (.atom (.ref 105 12)))) (.nat 2)), (.atom (.ref 78 62)),
  (.div (.add (.atom (.ref 94 31)) (.atom (.ref 94 30))) (.nat 2)), (.div (.add (.atom (.ref 94 32)) (.atom (.ref 94 32))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 19)) (.atom (.ref 105 12))) (.mul (.atom (.ref 109 18)) (.atom (.ref 105 12)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.ref 105 12))) (.mul (.atom (.ref 116 57)) (.atom (.ref 105 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 60)) (.atom (.ref 105 12))) (.mul (.atom (.ref 116 59)) (.atom (.ref 105 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 62)) (.atom (.ref 105 12))) (.mul (.atom (.ref 116 61)) (.atom (.ref 105 12)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 115 0)) (.atom (.ref 105 12))) (.mul (.atom (.ref 116 63)) (.atom (.ref 105 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 115 2)) (.atom (.ref 105 12))) (.mul (.atom (.ref 115 1)) (.atom (.ref 105 12)))) (.nat 2)), (.div (.add (.atom (.ref 86 45)) (.atom (.ref 86 46))) (.nat 2)),
  (.div (.add (.atom (.ref 86 47)) (.atom (.ref 86 47))) (.nat 2)), (.div (.add (.atom (.ref 94 33)) (.atom (.ref 94 33))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 105 13))) (.mul (.atom (.ref 116 54)) (.atom (.ref 105 13)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 105 13))) (.mul (.atom (.ref 109 16)) (.atom (.ref 105 13)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 105 13))) (.mul (.atom (.ref 142 6)) (.atom (.ref 105 13)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 105 13))) (.mul (.atom (.ref 142 9)) (.atom (.ref 105 13)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 105 13))) (.mul (.atom (.ref 141 11)) (.atom (.ref 105 13)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 105 13))) (.mul (.atom (.ref 141 18)) (.atom (.ref 105 13)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 105 13))) (.mul (.atom (.ref 141 27)) (.atom (.ref 105 13)))) (.nat 2)),
  (.div (.add (.atom (.ref 71 38)) (.atom (.ref 71 38))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 84 3))) (.mul (.atom (.ref 116 54)) (.atom (.ref 84 3)))) (.nat 2)), (.div (.add (.atom (.ref 71 39)) (.atom (.ref 71 39))) (.nat 2)),
  (.atom (.ref 78 62)), (.div (.add (.atom (.ref 86 46)) (.atom (.ref 86 45))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 99 6))) (.mul (.atom (.ref 109 16)) (.atom (.ref 99 6)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 99 6))) (.mul (.atom (.ref 142 6)) (.atom (.ref 99 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 99 6))) (.mul (.atom (.ref 142 9)) (.atom (.ref 99 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 99 6))) (.mul (.atom (.ref 141 11)) (.atom (.ref 99 6)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 99 6))) (.mul (.atom (.ref 141 18)) (.atom (.ref 99 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 99 6))) (.mul (.atom (.ref 141 27)) (.atom (.ref 99 6)))) (.nat 2)), (.div (.add (.atom (.ref 65 0)) (.atom (.ref 65 0))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 76 1))) (.mul (.atom (.ref 116 54)) (.atom (.ref 76 1)))) (.nat 2)), (.div (.add (.atom (.ref 62 61)) (.atom (.ref 62 61))) (.nat 2)), (.div (.add (.atom (.ref 58 14)) (.atom (.ref 58 14))) (.nat 2)),
  (.div (.add (.atom (.ref 122 16)) (.atom (.ref 122 16))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 138 49))) (.mul (.atom (.ref 116 54)) (.atom (.ref 138 49)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 138 49))) (.mul (.atom (.ref 109 16)) (.atom (.ref 138 49)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 138 49))) (.mul (.atom (.ref 142 6)) (.atom (.ref 138 49)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 138 49))) (.mul (.atom (.ref 142 9)) (.atom (.ref 138 49)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 138 49))) (.mul (.atom (.ref 141 11)) (.atom (.ref 138 49)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 138 49))) (.mul (.atom (.ref 141 18)) (.atom (.ref 138 49)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 138 49))) (.mul (.atom (.ref 141 27)) (.atom (.ref 138 49)))) (.nat 2)), (.div (.add (.atom (.ref 122 17)) (.atom (.ref 122 17))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 138 47))) (.mul (.atom (.ref 116 54)) (.atom (.ref 138 47)))) (.nat 2)), (.div (.add (.atom (.ref 122 18)) (.atom (.ref 122 18))) (.nat 2)), (.div (.add (.atom (.ref 122 19)) (.atom (.ref 122 19))) (.nat 2)),
  (.div (.add (.atom (.ref 122 20)) (.atom (.ref 122 20))) (.nat 2)), (.div (.add (.atom (.ref 122 21)) (.atom (.ref 122 21))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 138 45))) (.mul (.atom (.ref 116 54)) (.atom (.ref 138 45)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 138 45))) (.mul (.atom (.ref 109 16)) (.atom (.ref 138 45)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 138 45))) (.mul (.atom (.ref 142 6)) (.atom (.ref 138 45)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 138 45))) (.mul (.atom (.ref 142 9)) (.atom (.ref 138 45)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 138 45))) (.mul (.atom (.ref 141 11)) (.atom (.ref 138 45)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 138 45))) (.mul (.atom (.ref 141 18)) (.atom (.ref 138 45)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 138 45))) (.mul (.atom (.ref 141 27)) (.atom (.ref 138 45)))) (.nat 2)),
  (.div (.add (.atom (.ref 122 22)) (.atom (.ref 122 22))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 138 43))) (.mul (.atom (.ref 116 54)) (.atom (.ref 138 43)))) (.nat 2)), (.div (.add (.atom (.ref 122 23)) (.atom (.ref 122 23))) (.nat 2)),
  (.div (.add (.atom (.ref 122 24)) (.atom (.ref 122 24))) (.nat 2)), (.div (.add (.atom (.ref 122 25)) (.atom (.ref 122 25))) (.nat 2)), (.div (.add (.atom (.ref 122 26)) (.atom (.ref 122 26))) (.nat 2))]

theorem tracePiece41Out_ok : run syntaxOps syntaxTable tracePiece41Out =
    tracePiece41.map unroll := by code_refl

def tracePiece42Out : List Step := [
  (.div (.add (.atom (.ref 94 34)) (.atom (.ref 94 34))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 54)) (.atom (.ref 105 22))) (.mul (.atom (.ref 116 55)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.atom (.ref 94 35)) (.atom (.ref 94 35))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 16)) (.atom (.ref 105 22))) (.mul (.atom (.ref 109 17)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 18)) (.atom (.ref 105 22))) (.mul (.atom (.ref 109 19)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.atom (.ref 94 36)) (.atom (.ref 94 36))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 6)) (.atom (.ref 105 22))) (.mul (.atom (.ref 142 7)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 57)) (.atom (.ref 105 22))) (.mul (.atom (.ref 116 58)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 21)) (.atom (.ref 105 22))) (.mul (.atom (.ref 109 22)) (.atom (.ref 105 22)))) (.nat 2)),
  (.div (.add (.atom (.ref 94 37)) (.atom (.ref 94 37))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 9)) (.atom (.ref 105 22))) (.mul (.atom (.ref 142 10)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 59)) (.atom (.ref 105 22))) (.mul (.atom (.ref 116 60)) (.atom (.ref 105 22)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 23)) (.atom (.ref 105 22))) (.mul (.atom (.ref 109 24)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 11)) (.atom (.ref 105 22))) (.mul (.atom (.ref 142 12)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.atom (.ref 94 38)) (.atom (.ref 94 38))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 11)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 12)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 61)) (.atom (.ref 105 22))) (.mul (.atom (.ref 116 62)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 25)) (.atom (.ref 105 22))) (.mul (.atom (.ref 109 26)) (.atom (.ref 105 22)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 13)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 14)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 15)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 16)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.atom (.ref 94 39)) (.atom (.ref 94 39))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 18)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 19)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 63)) (.atom (.ref 105 22))) (.mul (.atom (.ref 115 0)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 27)) (.atom (.ref 105 22))) (.mul (.atom (.ref 109 28)) (.atom (.ref 105 22)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 20)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 21)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 22)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 23)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 24)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 25)) (.atom (.ref 105 22)))) (.nat 2)),
  (.div (.add (.atom (.ref 94 40)) (.atom (.ref 94 40))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 27)) (.atom (.ref 105 22))) (.mul (.atom (.ref 147 10)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 115 1)) (.atom (.ref 105 22))) (.mul (.atom (.ref 115 2)) (.atom (.ref 105 22)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 29)) (.atom (.ref 105 22))) (.mul (.atom (.ref 109 30)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 28)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 29)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 30)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 31)) (.atom (.ref 105 22)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 32)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 33)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 34)) (.atom (.ref 105 22))) (.mul (.atom (.ref 141 35)) (.atom (.ref 105 22)))) (.nat 2)), (.div (.add (.atom (.ref 94 41)) (.atom (.ref 94 41))) (.nat 2)),
  (.div (.add (.atom (.ref 94 42)) (.atom (.ref 94 42))) (.nat 2)), (.div (.add (.atom (.ref 94 43)) (.atom (.ref 94 44))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 105 20))) (.mul (.atom (.ref 109 16)) (.atom (.ref 105 20)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 105 20))) (.mul (.atom (.ref 142 6)) (.atom (.ref 105 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 105 20))) (.mul (.atom (.ref 142 9)) (.atom (.ref 105 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 105 20))) (.mul (.atom (.ref 141 11)) (.atom (.ref 105 20)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 105 20))) (.mul (.atom (.ref 141 18)) (.atom (.ref 105 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 105 20))) (.mul (.atom (.ref 141 27)) (.atom (.ref 105 20)))) (.nat 2)), (.atom (.ref 71 40)),
  (.div (.add (.atom (.ref 94 44)) (.atom (.ref 94 43))) (.nat 2)), (.div (.add (.atom (.ref 94 45)) (.atom (.ref 94 45))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 19)) (.atom (.ref 105 20))) (.mul (.atom (.ref 109 18)) (.atom (.ref 105 20)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.ref 105 20))) (.mul (.atom (.ref 116 57)) (.atom (.ref 105 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 60)) (.atom (.ref 105 20))) (.mul (.atom (.ref 116 59)) (.atom (.ref 105 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 62)) (.atom (.ref 105 20))) (.mul (.atom (.ref 116 61)) (.atom (.ref 105 20)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 115 0)) (.atom (.ref 105 20))) (.mul (.atom (.ref 116 63)) (.atom (.ref 105 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 115 2)) (.atom (.ref 105 20))) (.mul (.atom (.ref 115 1)) (.atom (.ref 105 20)))) (.nat 2)), (.div (.add (.atom (.ref 77 0)) (.atom (.ref 77 1))) (.nat 2)),
  (.div (.add (.atom (.ref 77 2)) (.atom (.ref 77 2))) (.nat 2)), (.div (.add (.atom (.ref 94 46)) (.atom (.ref 94 46))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 105 21))) (.mul (.atom (.ref 116 54)) (.atom (.ref 105 21)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 105 21))) (.mul (.atom (.ref 109 16)) (.atom (.ref 105 21)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 105 21))) (.mul (.atom (.ref 142 6)) (.atom (.ref 105 21)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 105 21))) (.mul (.atom (.ref 142 9)) (.atom (.ref 105 21)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 105 21))) (.mul (.atom (.ref 141 11)) (.atom (.ref 105 21)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 105 21))) (.mul (.atom (.ref 141 18)) (.atom (.ref 105 21)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 105 21))) (.mul (.atom (.ref 141 27)) (.atom (.ref 105 21)))) (.nat 2)),
  (.div (.add (.atom (.ref 71 41)) (.atom (.ref 71 41))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 84 8))) (.mul (.atom (.ref 116 54)) (.atom (.ref 84 8)))) (.nat 2)), (.div (.add (.atom (.ref 77 3)) (.atom (.ref 77 3))) (.nat 2)),
  (.atom (.ref 71 40)), (.div (.add (.atom (.ref 77 1)) (.atom (.ref 77 0))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 92 9))) (.mul (.atom (.ref 109 16)) (.atom (.ref 92 9)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 92 9))) (.mul (.atom (.ref 142 6)) (.atom (.ref 92 9)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 92 9))) (.mul (.atom (.ref 142 9)) (.atom (.ref 92 9)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 92 9))) (.mul (.atom (.ref 141 11)) (.atom (.ref 92 9)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 92 9))) (.mul (.atom (.ref 141 18)) (.atom (.ref 92 9)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 92 9))) (.mul (.atom (.ref 141 27)) (.atom (.ref 92 9)))) (.nat 2)), (.div (.add (.atom (.ref 65 1)) (.atom (.ref 65 1))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 76 4))) (.mul (.atom (.ref 116 54)) (.atom (.ref 76 4)))) (.nat 2)), (.div (.add (.atom (.ref 62 62)) (.atom (.ref 62 62))) (.nat 2)), (.div (.add (.atom (.ref 58 15)) (.atom (.ref 58 15))) (.nat 2)),
  (.div (.add (.atom (.ref 122 27)) (.atom (.ref 122 27))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 138 60))) (.mul (.atom (.ref 116 54)) (.atom (.ref 138 60)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 138 60))) (.mul (.atom (.ref 109 16)) (.atom (.ref 138 60)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 138 60))) (.mul (.atom (.ref 142 6)) (.atom (.ref 138 60)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 138 60))) (.mul (.atom (.ref 142 9)) (.atom (.ref 138 60)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 138 60))) (.mul (.atom (.ref 141 11)) (.atom (.ref 138 60)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 138 60))) (.mul (.atom (.ref 141 18)) (.atom (.ref 138 60)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 138 60))) (.mul (.atom (.ref 141 27)) (.atom (.ref 138 60)))) (.nat 2)), (.div (.add (.atom (.ref 122 28)) (.atom (.ref 122 28))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 138 58))) (.mul (.atom (.ref 116 54)) (.atom (.ref 138 58)))) (.nat 2)), (.div (.add (.atom (.ref 122 29)) (.atom (.ref 122 29))) (.nat 2)), (.div (.add (.atom (.ref 122 30)) (.atom (.ref 122 30))) (.nat 2)),
  (.div (.add (.atom (.ref 122 31)) (.atom (.ref 122 31))) (.nat 2)), (.div (.add (.atom (.ref 122 32)) (.atom (.ref 122 32))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 138 56))) (.mul (.atom (.ref 116 54)) (.atom (.ref 138 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 138 56))) (.mul (.atom (.ref 109 16)) (.atom (.ref 138 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 138 56))) (.mul (.atom (.ref 142 6)) (.atom (.ref 138 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 138 56))) (.mul (.atom (.ref 142 9)) (.atom (.ref 138 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 138 56))) (.mul (.atom (.ref 141 11)) (.atom (.ref 138 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 138 56))) (.mul (.atom (.ref 141 18)) (.atom (.ref 138 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 138 56))) (.mul (.atom (.ref 141 27)) (.atom (.ref 138 56)))) (.nat 2)),
  (.div (.add (.atom (.ref 122 33)) (.atom (.ref 122 33))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 138 54))) (.mul (.atom (.ref 116 54)) (.atom (.ref 138 54)))) (.nat 2)), (.div (.add (.atom (.ref 122 34)) (.atom (.ref 122 34))) (.nat 2)),
  (.div (.add (.atom (.ref 122 35)) (.atom (.ref 122 35))) (.nat 2)), (.div (.add (.atom (.ref 122 36)) (.atom (.ref 122 36))) (.nat 2)), (.div (.add (.atom (.ref 122 37)) (.atom (.ref 122 37))) (.nat 2)),
  (.div (.add (.atom (.ref 94 47)) (.atom (.ref 94 48))) (.nat 2)), (.div (.add (.atom (.ref 94 49)) (.atom (.ref 94 49))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 19)) (.atom (.ref 105 23))) (.mul (.atom (.ref 109 18)) (.atom (.ref 105 23)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.ref 105 23))) (.mul (.atom (.ref 116 57)) (.atom (.ref 105 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 60)) (.atom (.ref 105 23))) (.mul (.atom (.ref 116 59)) (.atom (.ref 105 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 62)) (.atom (.ref 105 23))) (.mul (.atom (.ref 116 61)) (.atom (.ref 105 23)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 115 0)) (.atom (.ref 105 23))) (.mul (.atom (.ref 116 63)) (.atom (.ref 105 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 115 2)) (.atom (.ref 105 23))) (.mul (.atom (.ref 115 1)) (.atom (.ref 105 23)))) (.nat 2)), (.div (.add (.atom (.ref 77 4)) (.atom (.ref 77 5))) (.nat 2)),
  (.div (.add (.atom (.ref 77 6)) (.atom (.ref 77 6))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 54)) (.atom (.ref 99 16))) (.mul (.atom (.ref 116 55)) (.atom (.ref 99 16)))) (.nat 2)), (.div (.add (.atom (.ref 71 42)) (.atom (.ref 71 43))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 54)) (.atom (.ref 137 1))) (.mul (.atom (.ref 116 55)) (.atom (.ref 137 1)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 54)) (.atom (.ref 137 0))) (.mul (.atom (.ref 116 55)) (.atom (.ref 137 0)))) (.nat 2)), (.div (.add (.atom (.ref 94 50)) (.atom (.ref 94 50))) (.nat 2)),
  (.div (.add (.atom (.ref 94 51)) (.atom (.ref 94 51))) (.nat 2)), (.div (.add (.atom (.ref 94 48)) (.atom (.ref 94 47))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 105 23))) (.mul (.atom (.ref 109 16)) (.atom (.ref 105 23)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 105 23))) (.mul (.atom (.ref 142 6)) (.atom (.ref 105 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 105 23))) (.mul (.atom (.ref 142 9)) (.atom (.ref 105 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 105 23))) (.mul (.atom (.ref 141 11)) (.atom (.ref 105 23)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 105 23))) (.mul (.atom (.ref 141 18)) (.atom (.ref 105 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 105 23))) (.mul (.atom (.ref 141 27)) (.atom (.ref 105 23)))) (.nat 2)), (.atom (.ref 71 44)),
  (.atom (.ref 71 45)), (.div (.add (.atom (.ref 86 48)) (.atom (.ref 86 48))) (.nat 2)), (.atom (.ref 65 2)),
  (.div (.add (.atom (.ref 122 38)) (.atom (.ref 122 38))) (.nat 2)), (.div (.add (.atom (.ref 122 39)) (.atom (.ref 122 39))) (.nat 2)), (.atom (.ref 94 52)),
  (.atom (.ref 86 49)), (.atom (.ref 86 49)), (.atom (.ref 94 52)),
  (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 105 24))) (.mul (.atom (.ref 109 16)) (.atom (.ref 105 24)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 105 24))) (.mul (.atom (.ref 142 6)) (.atom (.ref 105 24)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 105 24))) (.mul (.atom (.ref 142 9)) (.atom (.ref 105 24)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 105 24))) (.mul (.atom (.ref 141 11)) (.atom (.ref 105 24)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 105 24))) (.mul (.atom (.ref 141 18)) (.atom (.ref 105 24)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 105 24))) (.mul (.atom (.ref 141 27)) (.atom (.ref 105 24)))) (.nat 2)),
  (.atom (.ref 71 47)), (.atom (.ref 77 9)), (.div (.add (.atom (.ref 86 50)) (.atom (.ref 86 50))) (.nat 2)),
  (.atom (.ref 71 48)), (.div (.add (.atom (.ref 132 31)) (.atom (.ref 132 31))) (.nat 2)), (.div (.add (.atom (.ref 132 32)) (.atom (.ref 132 32))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 105 25))) (.mul (.atom (.ref 116 54)) (.atom (.ref 105 25)))) (.nat 2)), (.div (.add (.atom (.ref 94 54)) (.atom (.ref 94 54))) (.nat 2)), (.div (.add (.atom (.ref 94 55)) (.atom (.ref 94 55))) (.nat 2)),
  (.atom (.ref 71 44)), (.atom (.ref 71 45)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 92 11))) (.mul (.atom (.ref 109 16)) (.atom (.ref 92 11)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 92 11))) (.mul (.atom (.ref 142 6)) (.atom (.ref 92 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 92 11))) (.mul (.atom (.ref 142 9)) (.atom (.ref 92 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 92 11))) (.mul (.atom (.ref 141 11)) (.atom (.ref 92 11)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 92 11))) (.mul (.atom (.ref 141 18)) (.atom (.ref 92 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 92 11))) (.mul (.atom (.ref 141 27)) (.atom (.ref 92 11)))) (.nat 2)), (.atom (.ref 65 2)),
  (.div (.add (.atom (.ref 71 43)) (.atom (.ref 71 42))) (.nat 2)), (.div (.add (.atom (.ref 65 3)) (.atom (.ref 65 3))) (.nat 2)), (.div (.add (.atom (.ref 62 63)) (.atom (.ref 62 63))) (.nat 2)),
  (.div (.add (.atom (.ref 132 33)) (.atom (.ref 132 33))) (.nat 2)), (.div (.add (.atom (.ref 132 34)) (.atom (.ref 132 34))) (.nat 2)), (.atom (.ref 77 9)),
  (.atom (.ref 71 47)), (.div (.add (.atom (.ref 86 51)) (.atom (.ref 86 51))) (.nat 2)), (.atom (.ref 71 48))]

theorem tracePiece42Out_ok : run syntaxOps syntaxTable tracePiece42Out =
    tracePiece42.map unroll := by code_refl

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeOut11

/- Erdos1020General/TapeOut12.lean -/
section FileTapeOut12
/-! Check the output expressions against the original terms in order. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

def tracePiece43Out : List Step := [
  (.div (.add (.atom (.ref 86 52)) (.atom (.ref 86 52))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 54)) (.atom (.ref 94 56))) (.mul (.atom (.ref 116 55)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.atom (.ref 86 53)) (.atom (.ref 86 53))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 16)) (.atom (.ref 94 56))) (.mul (.atom (.ref 109 17)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 18)) (.atom (.ref 94 56))) (.mul (.atom (.ref 109 19)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.atom (.ref 86 54)) (.atom (.ref 86 54))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 6)) (.atom (.ref 94 56))) (.mul (.atom (.ref 142 7)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 57)) (.atom (.ref 94 56))) (.mul (.atom (.ref 116 58)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 21)) (.atom (.ref 94 56))) (.mul (.atom (.ref 109 22)) (.atom (.ref 94 56)))) (.nat 2)),
  (.div (.add (.atom (.ref 86 55)) (.atom (.ref 86 55))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 9)) (.atom (.ref 94 56))) (.mul (.atom (.ref 142 10)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 59)) (.atom (.ref 94 56))) (.mul (.atom (.ref 116 60)) (.atom (.ref 94 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 23)) (.atom (.ref 94 56))) (.mul (.atom (.ref 109 24)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 11)) (.atom (.ref 94 56))) (.mul (.atom (.ref 142 12)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.atom (.ref 86 56)) (.atom (.ref 86 56))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 11)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 12)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 61)) (.atom (.ref 94 56))) (.mul (.atom (.ref 116 62)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 25)) (.atom (.ref 94 56))) (.mul (.atom (.ref 109 26)) (.atom (.ref 94 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 13)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 14)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 15)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 16)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.atom (.ref 86 57)) (.atom (.ref 86 57))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 18)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 19)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 63)) (.atom (.ref 94 56))) (.mul (.atom (.ref 115 0)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 27)) (.atom (.ref 94 56))) (.mul (.atom (.ref 109 28)) (.atom (.ref 94 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 20)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 21)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 22)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 23)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 24)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 25)) (.atom (.ref 94 56)))) (.nat 2)),
  (.div (.add (.atom (.ref 86 58)) (.atom (.ref 86 58))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 27)) (.atom (.ref 94 56))) (.mul (.atom (.ref 147 10)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 115 1)) (.atom (.ref 94 56))) (.mul (.atom (.ref 115 2)) (.atom (.ref 94 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 29)) (.atom (.ref 94 56))) (.mul (.atom (.ref 109 30)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 28)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 29)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 30)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 31)) (.atom (.ref 94 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 32)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 33)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 34)) (.atom (.ref 94 56))) (.mul (.atom (.ref 141 35)) (.atom (.ref 94 56)))) (.nat 2)), (.div (.add (.atom (.ref 86 59)) (.atom (.ref 86 59))) (.nat 2)),
  (.div (.add (.atom (.ref 86 60)) (.atom (.ref 86 60))) (.nat 2)), (.div (.add (.atom (.ref 86 61)) (.atom (.ref 86 62))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 94 57))) (.mul (.atom (.ref 109 16)) (.atom (.ref 94 57)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 94 57))) (.mul (.atom (.ref 142 6)) (.atom (.ref 94 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 94 57))) (.mul (.atom (.ref 142 9)) (.atom (.ref 94 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 94 57))) (.mul (.atom (.ref 141 11)) (.atom (.ref 94 57)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 94 57))) (.mul (.atom (.ref 141 18)) (.atom (.ref 94 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 94 57))) (.mul (.atom (.ref 141 27)) (.atom (.ref 94 57)))) (.nat 2)), (.atom (.ref 65 4)),
  (.div (.add (.atom (.ref 86 62)) (.atom (.ref 86 61))) (.nat 2)), (.div (.add (.atom (.ref 86 63)) (.atom (.ref 86 63))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 19)) (.atom (.ref 94 57))) (.mul (.atom (.ref 109 18)) (.atom (.ref 94 57)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.ref 94 57))) (.mul (.atom (.ref 116 57)) (.atom (.ref 94 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 60)) (.atom (.ref 94 57))) (.mul (.atom (.ref 116 59)) (.atom (.ref 94 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 62)) (.atom (.ref 94 57))) (.mul (.atom (.ref 116 61)) (.atom (.ref 94 57)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 115 0)) (.atom (.ref 94 57))) (.mul (.atom (.ref 116 63)) (.atom (.ref 94 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 115 2)) (.atom (.ref 94 57))) (.mul (.atom (.ref 115 1)) (.atom (.ref 94 57)))) (.nat 2)), (.div (.add (.atom (.ref 71 50)) (.atom (.ref 71 51))) (.nat 2)),
  (.div (.add (.atom (.ref 71 52)) (.atom (.ref 71 52))) (.nat 2)), (.div (.add (.atom (.ref 85 0)) (.atom (.ref 85 0))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 94 58))) (.mul (.atom (.ref 116 54)) (.atom (.ref 94 58)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 94 58))) (.mul (.atom (.ref 109 16)) (.atom (.ref 94 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 94 58))) (.mul (.atom (.ref 142 6)) (.atom (.ref 94 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 94 58))) (.mul (.atom (.ref 142 9)) (.atom (.ref 94 58)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 94 58))) (.mul (.atom (.ref 141 11)) (.atom (.ref 94 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 94 58))) (.mul (.atom (.ref 141 18)) (.atom (.ref 94 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 94 58))) (.mul (.atom (.ref 141 27)) (.atom (.ref 94 58)))) (.nat 2)),
  (.div (.add (.atom (.ref 65 5)) (.atom (.ref 65 5))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 71 53))) (.mul (.atom (.ref 116 54)) (.atom (.ref 71 53)))) (.nat 2)), (.div (.add (.atom (.ref 71 54)) (.atom (.ref 71 54))) (.nat 2)),
  (.atom (.ref 65 4)), (.div (.add (.atom (.ref 71 51)) (.atom (.ref 71 50))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 77 11))) (.mul (.atom (.ref 109 16)) (.atom (.ref 77 11)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 77 11))) (.mul (.atom (.ref 142 6)) (.atom (.ref 77 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 77 11))) (.mul (.atom (.ref 142 9)) (.atom (.ref 77 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 77 11))) (.mul (.atom (.ref 141 11)) (.atom (.ref 77 11)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 77 11))) (.mul (.atom (.ref 141 18)) (.atom (.ref 77 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 77 11))) (.mul (.atom (.ref 141 27)) (.atom (.ref 77 11)))) (.nat 2)), (.div (.add (.atom (.ref 61 0)) (.atom (.ref 61 0))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 65 6))) (.mul (.atom (.ref 116 54)) (.atom (.ref 65 6)))) (.nat 2)), (.div (.add (.atom (.ref 61 1)) (.atom (.ref 61 1))) (.nat 2)), (.div (.add (.atom (.ref 58 16)) (.atom (.ref 58 16))) (.nat 2)),
  (.div (.add (.atom (.ref 71 55)) (.atom (.ref 71 55))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 77 12))) (.mul (.atom (.ref 116 54)) (.atom (.ref 77 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 77 12))) (.mul (.atom (.ref 109 16)) (.atom (.ref 77 12)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 77 12))) (.mul (.atom (.ref 142 6)) (.atom (.ref 77 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 77 12))) (.mul (.atom (.ref 142 9)) (.atom (.ref 77 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 77 12))) (.mul (.atom (.ref 141 11)) (.atom (.ref 77 12)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 77 12))) (.mul (.atom (.ref 141 18)) (.atom (.ref 77 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 77 12))) (.mul (.atom (.ref 141 27)) (.atom (.ref 77 12)))) (.nat 2)), (.div (.add (.atom (.ref 56 36)) (.atom (.ref 56 36))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 58 17))) (.mul (.atom (.ref 116 54)) (.atom (.ref 58 17)))) (.nat 2)), (.div (.add (.atom (.ref 56 37)) (.atom (.ref 56 37))) (.nat 2)), (.div (.add (.atom (.ref 54 8)) (.atom (.ref 54 8))) (.nat 2)),
  (.div (.add (.atom (.ref 122 40)) (.atom (.ref 122 40))) (.nat 2)), (.div (.add (.atom (.ref 77 13)) (.atom (.ref 77 13))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 85 1))) (.mul (.atom (.ref 116 54)) (.atom (.ref 85 1)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 109 17)) (.atom (.ref 85 1))) (.mul (.atom (.ref 109 16)) (.atom (.ref 85 1)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 7)) (.atom (.ref 85 1))) (.mul (.atom (.ref 142 6)) (.atom (.ref 85 1)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 10)) (.atom (.ref 85 1))) (.mul (.atom (.ref 142 9)) (.atom (.ref 85 1)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 141 12)) (.atom (.ref 85 1))) (.mul (.atom (.ref 141 11)) (.atom (.ref 85 1)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 141 19)) (.atom (.ref 85 1))) (.mul (.atom (.ref 141 18)) (.atom (.ref 85 1)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 147 10)) (.atom (.ref 85 1))) (.mul (.atom (.ref 141 27)) (.atom (.ref 85 1)))) (.nat 2)),
  (.div (.add (.atom (.ref 61 2)) (.atom (.ref 61 2))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 55)) (.atom (.ref 65 7))) (.mul (.atom (.ref 116 54)) (.atom (.ref 65 7)))) (.nat 2)), (.div (.add (.atom (.ref 65 8)) (.atom (.ref 65 8))) (.nat 2)),
  (.div (.add (.atom (.ref 56 38)) (.atom (.ref 56 38))) (.nat 2)), (.div (.add (.atom (.ref 122 41)) (.atom (.ref 122 41))) (.nat 2)), (.div (.add (.atom (.ref 122 42)) (.atom (.ref 122 42))) (.nat 2))]

theorem tracePiece43Out_ok : run syntaxOps syntaxTable tracePiece43Out =
    tracePiece43.map unroll := by code_refl

def tracePiece44Out : List Step := [
  (.atom (.ref 134 32)), (.atom (.ref 134 35)), (.atom (.ref 134 37)),
  (.atom (.ref 106 7)), (.atom (.ref 106 8)), (.atom (.ref 106 9)),
  (.atom (.ref 132 35)), (.atom (.ref 132 36)), (.atom (.ref 106 10)),
  (.atom (.ref 132 37)), (.atom (.ref 101 30)), (.atom (.ref 101 31)),
  (.atom (.ref 101 32)), (.atom (.ref 101 33)), (.atom (.ref 101 34)),
  (.div (.add (.mul (.atom (.ref 116 60)) .one) (.mul .one (.atom (.ref 116 60)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 60)) (.atom (.input 4))) (.mul (.atom (.input 4)) (.atom (.ref 116 60)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 60)) (.atom (.ref 126 2))) (.atom (.ref 106 11))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 60)) (.atom (.input 608))) (.atom (.ref 106 12))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 60)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.ref 116 60)))) (.nat 2)), (.div (.add (.atom (.ref 106 13)) (.atom (.ref 106 13))) (.nat 2)),
  (.atom (.ref 134 33)), (.div (.add (.atom (.ref 142 12)) (.atom (.ref 142 11))) (.nat 2)), (.div (.add (.atom (.ref 116 57)) (.atom (.ref 116 58))) (.nat 2)),
  (.div (.add (.atom (.ref 141 14)) (.atom (.ref 141 13))) (.nat 2)), (.div (.add (.atom (.ref 109 21)) (.atom (.ref 109 22))) (.nat 2)), (.div (.add (.mul (.atom (.input 46)) (.atom (.ref 116 60))) (.mul (.atom (.ref 116 60)) (.atom (.input 46)))) (.nat 2)),
  (.atom (.ref 134 34)), (.div (.add (.mul (.atom (.ref 116 58)) .one) (.mul .one (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.input 4))) (.mul (.atom (.input 4)) (.atom (.ref 116 58)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.ref 126 2))) (.atom (.ref 106 14))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.input 608))) (.atom (.ref 106 15))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.ref 116 58)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.ref 116 60))) (.mul (.atom (.ref 116 60)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 58)) (.atom (.input 46))) (.mul (.atom (.input 46)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.atom (.ref 106 16)) (.atom (.ref 106 16))) (.nat 2)),
  (.atom (.ref 134 53)), (.atom (.ref 134 55)), (.div (.add (.mul (.atom (.ref 142 12)) (.atom (.ref 126 2))) (.atom (.ref 113 2))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 12)) (.atom (.input 608))) (.atom (.ref 132 38))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 12)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.ref 142 12)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 12)) (.atom (.ref 116 60))) (.mul (.atom (.ref 116 60)) (.atom (.ref 142 12)))) (.nat 2)),
  (.atom (.ref 134 54)), (.div (.add (.mul (.atom (.ref 142 12)) (.atom (.ref 116 58))) (.mul (.atom (.ref 116 58)) (.atom (.ref 142 12)))) (.nat 2)), (.atom (.ref 127 46)),
  (.atom (.ref 134 38)), (.atom (.ref 134 40)), (.atom (.ref 113 3)),
  (.atom (.ref 141 37)), (.atom (.ref 106 17)), (.div (.add (.mul (.atom (.input 13)) (.atom (.ref 116 60))) (.mul (.atom (.ref 116 60)) (.atom (.input 13)))) (.nat 2)),
  (.atom (.ref 134 39)), (.div (.add (.mul (.atom (.input 13)) (.atom (.ref 116 58))) (.mul (.atom (.ref 116 58)) (.atom (.input 13)))) (.nat 2)), (.div (.add (.atom (.ref 134 57)) (.atom (.ref 134 56))) (.nat 2)),
  (.atom (.ref 134 41)), (.atom (.ref 141 38)), (.atom (.ref 141 39)),
  (.atom (.ref 113 4)), (.atom (.ref 141 40)), (.atom (.ref 106 18)),
  (.div (.add (.mul (.atom (.input 695)) (.atom (.ref 116 60))) (.mul (.atom (.ref 116 60)) (.atom (.input 695)))) (.nat 2)), (.atom (.ref 141 41)), (.div (.add (.mul (.atom (.input 695)) (.atom (.ref 116 58))) (.mul (.atom (.ref 116 58)) (.atom (.input 695)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 695)) (.atom (.ref 142 12))) (.mul (.atom (.ref 142 12)) (.atom (.input 695)))) (.nat 2)), (.div (.add (.atom (.ref 141 42)) (.atom (.ref 141 43))) (.nat 2)), (.atom (.ref 132 39)),
  (.atom (.ref 134 42)), (.atom (.ref 134 44)), (.div (.add (.mul (.atom (.input 26)) (.atom (.ref 126 2))) (.mul (.atom (.ref 126 2)) (.atom (.input 26)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 26)) (.atom (.input 608))) (.mul (.atom (.input 608)) (.atom (.input 26)))) (.nat 2)), (.div (.add (.mul (.atom (.input 26)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.input 26)))) (.nat 2)), (.div (.add (.mul (.atom (.input 26)) (.atom (.ref 116 60))) (.mul (.atom (.ref 116 60)) (.atom (.input 26)))) (.nat 2)),
  (.atom (.ref 134 43)), (.div (.add (.mul (.atom (.input 26)) (.atom (.ref 116 58))) (.mul (.atom (.ref 116 58)) (.atom (.input 26)))) (.nat 2)), (.div (.add (.atom (.ref 134 59)) (.atom (.ref 134 58))) (.nat 2)),
  (.atom (.ref 134 45)), (.div (.add (.mul (.atom (.input 26)) (.atom (.input 695))) (.mul (.atom (.input 695)) (.atom (.input 26)))) (.nat 2)), (.atom (.ref 134 46)),
  (.div (.add (.mul (.atom (.input 710)) .one) (.mul .one (.atom (.input 710)))) (.nat 2)), (.div (.add (.mul (.atom (.input 710)) (.atom (.input 4))) (.mul (.atom (.input 4)) (.atom (.input 710)))) (.nat 2)), (.div (.add (.mul (.atom (.input 710)) (.atom (.ref 126 2))) (.mul (.atom (.ref 126 2)) (.atom (.input 710)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 710)) (.atom (.input 608))) (.mul (.atom (.input 608)) (.atom (.input 710)))) (.nat 2)), (.div (.add (.mul (.atom (.input 710)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.input 710)))) (.nat 2)), (.div (.add (.mul (.atom (.input 710)) (.atom (.ref 116 60))) (.mul (.atom (.ref 116 60)) (.atom (.input 710)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 710)) (.atom (.input 46))) (.mul (.atom (.input 46)) (.atom (.input 710)))) (.nat 2)), (.div (.add (.mul (.atom (.input 710)) (.atom (.ref 116 58))) (.mul (.atom (.ref 116 58)) (.atom (.input 710)))) (.nat 2)), (.div (.add (.mul (.atom (.input 710)) (.atom (.ref 142 12))) (.mul (.atom (.ref 142 12)) (.atom (.input 710)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 710)) (.atom (.input 13))) (.mul (.atom (.input 13)) (.atom (.input 710)))) (.nat 2)), (.div (.add (.mul (.atom (.input 710)) (.atom (.input 695))) (.mul (.atom (.input 695)) (.atom (.input 710)))) (.nat 2)), (.div (.add (.mul (.atom (.input 710)) (.atom (.input 26))) (.mul (.atom (.input 26)) (.atom (.input 710)))) (.nat 2)),
  (.div (.add (.atom (.ref 141 45)) (.atom (.ref 141 45))) (.nat 2)), (.atom (.ref 134 47)), (.atom (.ref 134 49)),
  (.div (.add (.mul (.atom (.ref 142 37)) (.atom (.ref 126 2))) (.mul (.atom (.ref 126 2)) (.atom (.ref 142 37)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 37)) (.atom (.input 608))) (.mul (.atom (.input 608)) (.atom (.ref 142 37)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 37)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.ref 142 37)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 37)) (.atom (.ref 116 60))) (.mul (.atom (.ref 116 60)) (.atom (.ref 142 37)))) (.nat 2)), (.atom (.ref 134 48)), (.div (.add (.mul (.atom (.ref 142 37)) (.atom (.ref 116 58))) (.mul (.atom (.ref 116 58)) (.atom (.ref 142 37)))) (.nat 2)),
  (.div (.add (.atom (.ref 134 61)) (.atom (.ref 134 60))) (.nat 2)), (.atom (.ref 134 50)), (.div (.add (.mul (.atom (.ref 142 37)) (.atom (.input 695))) (.mul (.atom (.input 695)) (.atom (.ref 142 37)))) (.nat 2)),
  (.atom (.ref 134 51)), (.div (.add (.mul (.atom (.ref 142 37)) (.atom (.input 710))) (.mul (.atom (.input 710)) (.atom (.ref 142 37)))) (.nat 2)), (.atom (.ref 127 45)),
  (.atom (.ref 134 63)), (.atom (.ref 133 1)), (.div (.add (.mul (.atom (.ref 142 38)) (.atom (.ref 126 2))) (.mul (.atom (.ref 126 2)) (.atom (.ref 142 38)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 38)) (.atom (.input 608))) (.mul (.atom (.input 608)) (.atom (.ref 142 38)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 38)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.ref 142 38)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 38)) (.atom (.ref 116 60))) (.mul (.atom (.ref 116 60)) (.atom (.ref 142 38)))) (.nat 2)),
  (.atom (.ref 133 0)), (.div (.add (.mul (.atom (.ref 142 38)) (.atom (.ref 116 58))) (.mul (.atom (.ref 116 58)) (.atom (.ref 142 38)))) (.nat 2)), (.atom (.ref 133 5)),
  (.atom (.ref 133 2)), (.div (.add (.mul (.atom (.ref 142 38)) (.atom (.input 695))) (.mul (.atom (.input 695)) (.atom (.ref 142 38)))) (.nat 2)), (.atom (.ref 133 3)),
  (.div (.add (.mul (.atom (.ref 142 38)) (.atom (.input 710))) (.mul (.atom (.input 710)) (.atom (.ref 142 38)))) (.nat 2)), (.atom (.ref 133 4)), (.atom (.ref 127 47)),
  (.atom (.ref 132 40)), (.atom (.ref 132 41)), (.atom (.ref 106 19)),
  (.atom (.ref 132 42)), (.atom (.ref 101 35)), (.div (.add (.atom (.ref 106 20)) (.mul (.atom (.ref 116 60)) (.atom (.input 612)))) (.nat 2)),
  (.atom (.ref 132 43)), (.div (.add (.atom (.ref 106 21)) (.mul (.atom (.ref 116 58)) (.atom (.input 612)))) (.nat 2)), (.div (.add (.atom (.ref 132 44)) (.mul (.atom (.ref 142 12)) (.atom (.input 612)))) (.nat 2)),
  (.div (.add (.atom (.ref 141 46)) (.atom (.ref 141 47))) (.nat 2)), (.div (.add (.atom (.ref 141 48)) (.atom (.ref 141 49))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.input 26))) (.mul (.atom (.input 26)) (.atom (.input 612)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 612)) (.atom (.input 710))) (.mul (.atom (.input 710)) (.atom (.input 612)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 142 37))) (.mul (.atom (.ref 142 37)) (.atom (.input 612)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 142 38))) (.mul (.atom (.ref 142 38)) (.atom (.input 612)))) (.nat 2)),
  (.atom (.ref 132 45)), (.atom (.ref 132 46)), (.atom (.ref 132 47)),
  (.atom (.ref 106 22)), (.atom (.ref 132 48)), (.atom (.ref 101 36)),
  (.div (.add (.atom (.ref 106 23)) (.mul (.atom (.ref 116 60)) (.atom (.input 613)))) (.nat 2)), (.atom (.ref 132 49)), (.div (.add (.atom (.ref 106 24)) (.mul (.atom (.ref 116 58)) (.atom (.input 613)))) (.nat 2)),
  (.div (.add (.atom (.ref 132 50)) (.mul (.atom (.ref 142 12)) (.atom (.input 613)))) (.nat 2)), (.div (.add (.atom (.ref 141 50)) (.atom (.ref 141 51))) (.nat 2)), (.div (.add (.atom (.ref 141 52)) (.atom (.ref 141 53))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 613)) (.atom (.input 26))) (.mul (.atom (.input 26)) (.atom (.input 613)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.input 710))) (.mul (.atom (.input 710)) (.atom (.input 613)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 142 37))) (.mul (.atom (.ref 142 37)) (.atom (.input 613)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 142 38))) (.mul (.atom (.ref 142 38)) (.atom (.input 613)))) (.nat 2)), (.atom (.ref 132 51)), (.atom (.ref 132 52))]

theorem tracePiece44Out_ok : run syntaxOps syntaxTable tracePiece44Out =
    tracePiece44.map unroll := by code_refl

def tracePiece45Out : List Step := [
  (.atom (.ref 134 32)), (.atom (.ref 134 33)), (.atom (.ref 134 34)),
  (.atom (.ref 134 35)), (.atom (.ref 134 36)), (.atom (.ref 134 37)),
  (.atom (.ref 106 7)), (.div (.add (.atom (.ref 116 58)) (.atom (.ref 116 57))) (.nat 2)), (.atom (.ref 106 8)),
  (.atom (.ref 106 9)), (.atom (.ref 132 35)), (.div (.add (.atom (.ref 141 13)) (.atom (.ref 141 14))) (.nat 2)),
  (.atom (.ref 132 36)), (.atom (.ref 106 10)), (.atom (.ref 132 37)),
  (.atom (.ref 101 30)), (.div (.add (.atom (.ref 109 22)) (.atom (.ref 109 21))) (.nat 2)), (.atom (.ref 101 31)),
  (.atom (.ref 101 32)), (.atom (.ref 101 33)), (.atom (.ref 101 34)),
  (.div (.add (.mul (.atom (.ref 110 54)) .one) (.mul .one (.atom (.ref 110 54)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.input 46))) (.mul (.atom (.input 46)) (.atom (.ref 110 54)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.input 4))) (.mul (.atom (.input 4)) (.atom (.ref 110 54)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 126 2))) (.mul (.atom (.ref 126 2)) (.atom (.ref 110 54)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.input 608))) (.mul (.atom (.input 608)) (.atom (.ref 110 54)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.ref 110 54)))) (.nat 2)),
  (.div (.add (.atom (.ref 101 37)) (.atom (.ref 101 37))) (.nat 2)), (.div (.add (.atom (.ref 141 54)) (.atom (.ref 141 55))) (.nat 2)), (.div (.add (.atom (.ref 141 56)) (.atom (.ref 141 57))) (.nat 2)),
  (.div (.add (.atom (.ref 141 58)) (.atom (.ref 141 59))) (.nat 2)), (.div (.add (.atom (.ref 113 5)) (.atom (.ref 113 6))) (.nat 2)), (.div (.add (.mul (.atom (.input 604)) (.atom (.input 608))) (.mul (.atom (.input 608)) (.atom (.input 604)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 604)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.input 604)))) (.nat 2)), (.div (.add (.mul (.atom (.input 604)) (.atom (.ref 110 54))) (.mul (.atom (.ref 110 54)) (.atom (.input 604)))) (.nat 2)), (.div (.add (.atom (.ref 141 60)) (.atom (.ref 141 60))) (.nat 2)),
  (.atom (.ref 132 40)), (.atom (.ref 132 43)), (.atom (.ref 132 41)),
  (.atom (.ref 106 19)), (.atom (.ref 132 42)), (.atom (.ref 101 35)),
  (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 110 54))) (.mul (.atom (.ref 110 54)) (.atom (.input 612)))) (.nat 2)), (.div (.add (.atom (.ref 141 61)) (.atom (.ref 141 62))) (.nat 2)), (.atom (.ref 132 45)),
  (.atom (.ref 132 46)), (.atom (.ref 132 49)), (.atom (.ref 132 47)),
  (.atom (.ref 106 22)), (.atom (.ref 132 48)), (.atom (.ref 101 36)),
  (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 110 54))) (.mul (.atom (.ref 110 54)) (.atom (.input 613)))) (.nat 2)), (.div (.add (.atom (.ref 141 63)) (.atom (.ref 140 0))) (.nat 2)), (.atom (.ref 132 51)),
  (.atom (.ref 132 52)), (.div (.add (.mul (.atom (.ref 133 37)) .one) (.mul .one (.atom (.ref 133 37)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 133 37)) (.atom (.input 46))) (.mul (.atom (.input 46)) (.atom (.ref 133 37)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 133 37)) (.atom (.input 4))) (.mul (.atom (.input 4)) (.atom (.ref 133 37)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 133 37)) (.atom (.ref 126 2))) (.mul (.atom (.ref 126 2)) (.atom (.ref 133 37)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 133 37)) (.atom (.input 608))) (.mul (.atom (.input 608)) (.atom (.ref 133 37)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 133 37)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.ref 133 37)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 133 37)) (.atom (.ref 110 54))) (.mul (.atom (.ref 110 54)) (.atom (.ref 133 37)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 133 37)) (.atom (.input 604))) (.mul (.atom (.input 604)) (.atom (.ref 133 37)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 133 37)) (.atom (.input 612))) (.mul (.atom (.input 612)) (.atom (.ref 133 37)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 133 37)) (.atom (.input 613))) (.mul (.atom (.input 613)) (.atom (.ref 133 37)))) (.nat 2)), (.div (.add (.atom (.ref 122 43)) (.atom (.ref 122 43))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 603)) .one) (.mul .one (.atom (.input 603)))) (.nat 2)), (.div (.add (.mul (.atom (.input 603)) (.atom (.input 46))) (.mul (.atom (.input 46)) (.atom (.input 603)))) (.nat 2)), (.div (.add (.mul (.atom (.input 603)) (.atom (.input 4))) (.mul (.atom (.input 4)) (.atom (.input 603)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 603)) (.atom (.ref 126 2))) (.mul (.atom (.ref 126 2)) (.atom (.input 603)))) (.nat 2)), (.div (.add (.mul (.atom (.input 603)) (.atom (.input 608))) (.mul (.atom (.input 608)) (.atom (.input 603)))) (.nat 2)), (.div (.add (.mul (.atom (.input 603)) (.atom (.ref 116 15))) (.mul (.atom (.ref 116 15)) (.atom (.input 603)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 603)) (.atom (.ref 110 54))) (.mul (.atom (.ref 110 54)) (.atom (.input 603)))) (.nat 2)), (.div (.add (.mul (.atom (.input 603)) (.atom (.input 604))) (.mul (.atom (.input 604)) (.atom (.input 603)))) (.nat 2)), (.div (.add (.mul (.atom (.input 603)) (.atom (.input 612))) (.mul (.atom (.input 612)) (.atom (.input 603)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 603)) (.atom (.input 613))) (.mul (.atom (.input 613)) (.atom (.input 603)))) (.nat 2)), (.div (.add (.mul (.atom (.input 603)) (.atom (.ref 133 37))) (.mul (.atom (.ref 133 37)) (.atom (.input 603)))) (.nat 2)), (.div (.add (.atom (.ref 140 1)) (.atom (.ref 140 1))) (.nat 2)),
  (.atom (.ref 141 38)), (.atom (.ref 141 41)), (.atom (.ref 141 39)),
  (.atom (.ref 113 4)), (.atom (.ref 141 40)), (.atom (.ref 106 18)),
  (.div (.add (.mul (.atom (.input 695)) (.atom (.ref 110 54))) (.mul (.atom (.ref 110 54)) (.atom (.input 695)))) (.nat 2)), (.div (.add (.mul (.atom (.input 695)) (.atom (.input 604))) (.mul (.atom (.input 604)) (.atom (.input 695)))) (.nat 2)), (.div (.add (.atom (.ref 141 49)) (.atom (.ref 141 48))) (.nat 2)),
  (.div (.add (.atom (.ref 141 53)) (.atom (.ref 141 52))) (.nat 2)), (.div (.add (.mul (.atom (.input 695)) (.atom (.ref 133 37))) (.mul (.atom (.ref 133 37)) (.atom (.input 695)))) (.nat 2)), (.div (.add (.mul (.atom (.input 695)) (.atom (.input 603))) (.mul (.atom (.input 603)) (.atom (.input 695)))) (.nat 2)),
  (.atom (.ref 132 39)), (.atom (.ref 134 38)), (.atom (.ref 134 39)),
  (.atom (.ref 134 40)), (.atom (.ref 113 3)), (.atom (.ref 141 37)),
  (.atom (.ref 106 17)), (.div (.add (.mul (.atom (.input 13)) (.atom (.ref 110 54))) (.mul (.atom (.ref 110 54)) (.atom (.input 13)))) (.nat 2)), (.div (.add (.mul (.atom (.input 13)) (.atom (.input 604))) (.mul (.atom (.input 604)) (.atom (.input 13)))) (.nat 2)),
  (.div (.add (.atom (.ref 141 47)) (.atom (.ref 141 46))) (.nat 2)), (.div (.add (.atom (.ref 141 51)) (.atom (.ref 141 50))) (.nat 2)), (.div (.add (.mul (.atom (.input 13)) (.atom (.ref 133 37))) (.mul (.atom (.ref 133 37)) (.atom (.input 13)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 13)) (.atom (.input 603))) (.mul (.atom (.input 603)) (.atom (.input 13)))) (.nat 2)), (.div (.add (.atom (.ref 141 43)) (.atom (.ref 141 42))) (.nat 2)), (.atom (.ref 134 41)),
  (.div (.add (.atom (.ref 113 7)) (.atom (.ref 113 7))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 116 54))) (.mul (.atom (.ref 126 2)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 106 25)) (.atom (.ref 106 25))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 142 9))) (.mul (.atom (.ref 126 2)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 116 59))) (.atom (.ref 106 11))) (.nat 2)), (.div (.add (.atom (.ref 113 8)) (.atom (.ref 113 8))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 54))) (.mul (.atom (.ref 126 2)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 113 5))) (.mul (.atom (.ref 126 2)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 58))) (.mul (.atom (.ref 126 2)) (.atom (.ref 141 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 113 9)) (.atom (.ref 113 9))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 18))) (.mul (.atom (.ref 126 2)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 116 63))) (.mul (.atom (.ref 126 2)) (.atom (.ref 115 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 22))) (.mul (.atom (.ref 126 2)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 61))) (.mul (.atom (.ref 126 2)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 113 10)) (.atom (.ref 113 10))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 27))) (.mul (.atom (.ref 126 2)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 115 1))) (.mul (.atom (.ref 126 2)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 30))) (.mul (.atom (.ref 126 2)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 63))) (.mul (.atom (.ref 126 2)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 34))) (.mul (.atom (.ref 126 2)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 113 11)) (.atom (.ref 113 11))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 142 6))) (.mul (.atom (.ref 126 2)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 116 57))) (.atom (.ref 106 14))) (.nat 2)), (.div (.add (.atom (.ref 113 2)) (.mul (.atom (.ref 126 2)) (.atom (.ref 142 11)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 57))) (.mul (.atom (.ref 126 2)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 21))) (.mul (.atom (.ref 126 2)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 2)) (.atom (.ref 141 29))) (.mul (.atom (.ref 126 2)) (.atom (.ref 141 28)))) (.nat 2)),
  (.div (.add (.atom (.ref 113 12)) (.atom (.ref 113 12))) (.nat 2)), (.div (.add (.atom (.ref 106 26)) (.atom (.ref 106 26))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 116 54))) (.mul (.atom (.ref 116 14)) (.atom (.ref 116 55)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 27)) (.atom (.ref 106 27))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 142 9))) (.mul (.atom (.ref 116 14)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 116 59))) (.mul (.atom (.ref 116 14)) (.atom (.ref 116 60)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 28)) (.atom (.ref 106 28))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 54))) (.mul (.atom (.ref 116 14)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 113 5))) (.mul (.atom (.ref 116 14)) (.atom (.ref 113 6)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 58))) (.mul (.atom (.ref 116 14)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 106 29)) (.atom (.ref 106 29))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 18))) (.mul (.atom (.ref 116 14)) (.atom (.ref 141 19)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 116 63))) (.mul (.atom (.ref 116 14)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 22))) (.mul (.atom (.ref 116 14)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 61))) (.mul (.atom (.ref 116 14)) (.atom (.ref 141 62)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 30)) (.atom (.ref 106 30))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 27))) (.mul (.atom (.ref 116 14)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 115 1))) (.mul (.atom (.ref 116 14)) (.atom (.ref 115 2)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 30))) (.mul (.atom (.ref 116 14)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 63))) (.mul (.atom (.ref 116 14)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 34))) (.mul (.atom (.ref 116 14)) (.atom (.ref 141 35)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 31)) (.atom (.ref 106 31))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 142 6))) (.mul (.atom (.ref 116 14)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 116 57))) (.mul (.atom (.ref 116 14)) (.atom (.ref 116 58)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 142 12))) (.mul (.atom (.ref 116 14)) (.atom (.ref 142 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 57))) (.mul (.atom (.ref 116 14)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 21))) (.mul (.atom (.ref 116 14)) (.atom (.ref 141 20)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 116 14)) (.atom (.ref 141 29))) (.mul (.atom (.ref 116 14)) (.atom (.ref 141 28)))) (.nat 2)), (.div (.add (.atom (.ref 106 32)) (.atom (.ref 106 32))) (.nat 2)), (.div (.add (.atom (.ref 94 59)) (.atom (.ref 94 59))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 116 54))) (.mul (.atom (.ref 102 30)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 94 60)) (.atom (.ref 94 60))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 142 9))) (.mul (.atom (.ref 102 30)) (.atom (.ref 142 10)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 116 59))) (.mul (.atom (.ref 102 30)) (.atom (.ref 116 60)))) (.nat 2)), (.div (.add (.atom (.ref 94 61)) (.atom (.ref 94 61))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 54))) (.mul (.atom (.ref 102 30)) (.atom (.ref 141 55)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 113 5))) (.mul (.atom (.ref 102 30)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 58))) (.mul (.atom (.ref 102 30)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 94 62)) (.atom (.ref 94 62))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 18))) (.mul (.atom (.ref 102 30)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 116 63))) (.mul (.atom (.ref 102 30)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 22))) (.mul (.atom (.ref 102 30)) (.atom (.ref 141 23)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 61))) (.mul (.atom (.ref 102 30)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 94 63)) (.atom (.ref 94 63))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 27))) (.mul (.atom (.ref 102 30)) (.atom (.ref 147 10)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 115 1))) (.mul (.atom (.ref 102 30)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 30))) (.mul (.atom (.ref 102 30)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 63))) (.mul (.atom (.ref 102 30)) (.atom (.ref 140 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 34))) (.mul (.atom (.ref 102 30)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 93 0)) (.atom (.ref 93 0))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 142 6))) (.mul (.atom (.ref 102 30)) (.atom (.ref 142 7)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 116 57))) (.mul (.atom (.ref 102 30)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 142 12))) (.mul (.atom (.ref 102 30)) (.atom (.ref 142 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 57))) (.mul (.atom (.ref 102 30)) (.atom (.ref 141 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 21))) (.mul (.atom (.ref 102 30)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 30)) (.atom (.ref 141 29))) (.mul (.atom (.ref 102 30)) (.atom (.ref 141 28)))) (.nat 2)), (.div (.add (.atom (.ref 93 1)) (.atom (.ref 93 1))) (.nat 2)),
  (.div (.add (.atom (.ref 93 2)) (.atom (.ref 93 2))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 116 54))) (.mul (.atom (.ref 102 34)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 93 3)) (.atom (.ref 93 3))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 142 9))) (.mul (.atom (.ref 102 34)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 116 59))) (.mul (.atom (.ref 102 34)) (.atom (.ref 116 60)))) (.nat 2)), (.div (.add (.atom (.ref 93 4)) (.atom (.ref 93 4))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 54))) (.mul (.atom (.ref 102 34)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 113 5))) (.mul (.atom (.ref 102 34)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 58))) (.mul (.atom (.ref 102 34)) (.atom (.ref 141 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 93 5)) (.atom (.ref 93 5))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 18))) (.mul (.atom (.ref 102 34)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 116 63))) (.mul (.atom (.ref 102 34)) (.atom (.ref 115 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 22))) (.mul (.atom (.ref 102 34)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 61))) (.mul (.atom (.ref 102 34)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 93 6)) (.atom (.ref 93 6))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 27))) (.mul (.atom (.ref 102 34)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 115 1))) (.mul (.atom (.ref 102 34)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 30))) (.mul (.atom (.ref 102 34)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 63))) (.mul (.atom (.ref 102 34)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 34))) (.mul (.atom (.ref 102 34)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 93 7)) (.atom (.ref 93 7))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 142 6))) (.mul (.atom (.ref 102 34)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 116 57))) (.mul (.atom (.ref 102 34)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 142 12))) (.mul (.atom (.ref 102 34)) (.atom (.ref 142 11)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 57))) (.mul (.atom (.ref 102 34)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 21))) (.mul (.atom (.ref 102 34)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 34)) (.atom (.ref 141 29))) (.mul (.atom (.ref 102 34)) (.atom (.ref 141 28)))) (.nat 2)),
  (.div (.add (.atom (.ref 93 8)) (.atom (.ref 93 8))) (.nat 2))]

theorem tracePiece45Out_ok : run syntaxOps syntaxTable tracePiece45Out =
    tracePiece45.map unroll := by code_refl

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeOut12

/- Erdos1020General/TapeOut13.lean -/
section FileTapeOut13
/-! Check the output expressions against the original terms in order. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

def tracePiece50Out : List Step := [
  (.div (.add (.atom (.ref 132 53)) (.atom (.ref 132 53))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 116 54))) (.mul (.atom (.ref 142 43)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 106 33)) (.atom (.ref 106 33))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 142 9))) (.mul (.atom (.ref 142 43)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 116 59))) (.mul (.atom (.ref 142 43)) (.atom (.ref 116 60)))) (.nat 2)), (.div (.add (.atom (.ref 132 54)) (.atom (.ref 132 54))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 54))) (.mul (.atom (.ref 142 43)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 113 5))) (.mul (.atom (.ref 142 43)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 58))) (.mul (.atom (.ref 142 43)) (.atom (.ref 141 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 132 55)) (.atom (.ref 132 55))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 18))) (.mul (.atom (.ref 142 43)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 116 63))) (.mul (.atom (.ref 142 43)) (.atom (.ref 115 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 22))) (.mul (.atom (.ref 142 43)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 61))) (.mul (.atom (.ref 142 43)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 132 56)) (.atom (.ref 132 56))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 27))) (.mul (.atom (.ref 142 43)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 115 1))) (.mul (.atom (.ref 142 43)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 30))) (.mul (.atom (.ref 142 43)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 63))) (.mul (.atom (.ref 142 43)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 34))) (.mul (.atom (.ref 142 43)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 132 57)) (.atom (.ref 132 57))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 142 6))) (.mul (.atom (.ref 142 43)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 116 57))) (.mul (.atom (.ref 142 43)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 142 12))) (.mul (.atom (.ref 142 43)) (.atom (.ref 142 11)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 57))) (.mul (.atom (.ref 142 43)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 21))) (.mul (.atom (.ref 142 43)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 43)) (.atom (.ref 141 29))) (.mul (.atom (.ref 142 43)) (.atom (.ref 141 28)))) (.nat 2)),
  (.div (.add (.atom (.ref 132 58)) (.atom (.ref 132 58))) (.nat 2)), (.div (.add (.atom (.ref 93 9)) (.atom (.ref 93 9))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 116 54))) (.mul (.atom (.ref 102 38)) (.atom (.ref 116 55)))) (.nat 2)),
  (.div (.add (.atom (.ref 93 10)) (.atom (.ref 93 10))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 142 9))) (.mul (.atom (.ref 102 38)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 116 59))) (.mul (.atom (.ref 102 38)) (.atom (.ref 116 60)))) (.nat 2)),
  (.div (.add (.atom (.ref 93 11)) (.atom (.ref 93 11))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 54))) (.mul (.atom (.ref 102 38)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 113 5))) (.mul (.atom (.ref 102 38)) (.atom (.ref 113 6)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 58))) (.mul (.atom (.ref 102 38)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 93 12)) (.atom (.ref 93 12))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 18))) (.mul (.atom (.ref 102 38)) (.atom (.ref 141 19)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 116 63))) (.mul (.atom (.ref 102 38)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 22))) (.mul (.atom (.ref 102 38)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 61))) (.mul (.atom (.ref 102 38)) (.atom (.ref 141 62)))) (.nat 2)),
  (.div (.add (.atom (.ref 93 13)) (.atom (.ref 93 13))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 27))) (.mul (.atom (.ref 102 38)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 115 1))) (.mul (.atom (.ref 102 38)) (.atom (.ref 115 2)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 30))) (.mul (.atom (.ref 102 38)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 63))) (.mul (.atom (.ref 102 38)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 34))) (.mul (.atom (.ref 102 38)) (.atom (.ref 141 35)))) (.nat 2)),
  (.div (.add (.atom (.ref 93 14)) (.atom (.ref 93 14))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 142 6))) (.mul (.atom (.ref 102 38)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 116 57))) (.mul (.atom (.ref 102 38)) (.atom (.ref 116 58)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 142 12))) (.mul (.atom (.ref 102 38)) (.atom (.ref 142 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 57))) (.mul (.atom (.ref 102 38)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 21))) (.mul (.atom (.ref 102 38)) (.atom (.ref 141 20)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 102 38)) (.atom (.ref 141 29))) (.mul (.atom (.ref 102 38)) (.atom (.ref 141 28)))) (.nat 2)), (.div (.add (.atom (.ref 93 15)) (.atom (.ref 93 15))) (.nat 2)), (.div (.add (.atom (.ref 101 38)) (.atom (.ref 101 38))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 116 54))) (.mul (.atom (.ref 110 54)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 101 39)) (.atom (.ref 101 39))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 142 9))) (.mul (.atom (.ref 110 54)) (.atom (.ref 142 10)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 116 59))) (.mul (.atom (.ref 110 54)) (.atom (.ref 116 60)))) (.nat 2)), (.div (.add (.atom (.ref 101 40)) (.atom (.ref 101 40))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 54))) (.mul (.atom (.ref 110 54)) (.atom (.ref 141 55)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 113 5))) (.mul (.atom (.ref 110 54)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 58))) (.mul (.atom (.ref 110 54)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 101 41)) (.atom (.ref 101 41))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 18))) (.mul (.atom (.ref 110 54)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 116 63))) (.mul (.atom (.ref 110 54)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 22))) (.mul (.atom (.ref 110 54)) (.atom (.ref 141 23)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 61))) (.mul (.atom (.ref 110 54)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 101 42)) (.atom (.ref 101 42))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 27))) (.mul (.atom (.ref 110 54)) (.atom (.ref 147 10)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 115 1))) (.mul (.atom (.ref 110 54)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 30))) (.mul (.atom (.ref 110 54)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 63))) (.mul (.atom (.ref 110 54)) (.atom (.ref 140 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 34))) (.mul (.atom (.ref 110 54)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 101 43)) (.atom (.ref 101 43))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 142 6))) (.mul (.atom (.ref 110 54)) (.atom (.ref 142 7)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 116 57))) (.mul (.atom (.ref 110 54)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 142 12))) (.mul (.atom (.ref 110 54)) (.atom (.ref 142 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 57))) (.mul (.atom (.ref 110 54)) (.atom (.ref 141 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 21))) (.mul (.atom (.ref 110 54)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 54)) (.atom (.ref 141 29))) (.mul (.atom (.ref 110 54)) (.atom (.ref 141 28)))) (.nat 2)), (.div (.add (.atom (.ref 101 44)) (.atom (.ref 101 44))) (.nat 2)),
  (.div (.add (.atom (.ref 101 45)) (.atom (.ref 101 45))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 116 54))) (.mul (.atom (.ref 110 55)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 101 46)) (.atom (.ref 101 46))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 142 9))) (.mul (.atom (.ref 110 55)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 116 59))) (.mul (.atom (.ref 110 55)) (.atom (.ref 116 60)))) (.nat 2)), (.div (.add (.atom (.ref 101 47)) (.atom (.ref 101 47))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 54))) (.mul (.atom (.ref 110 55)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 113 5))) (.mul (.atom (.ref 110 55)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 58))) (.mul (.atom (.ref 110 55)) (.atom (.ref 141 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 101 48)) (.atom (.ref 101 48))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 18))) (.mul (.atom (.ref 110 55)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 116 63))) (.mul (.atom (.ref 110 55)) (.atom (.ref 115 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 22))) (.mul (.atom (.ref 110 55)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 61))) (.mul (.atom (.ref 110 55)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 101 49)) (.atom (.ref 101 49))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 27))) (.mul (.atom (.ref 110 55)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 115 1))) (.mul (.atom (.ref 110 55)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 30))) (.mul (.atom (.ref 110 55)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 63))) (.mul (.atom (.ref 110 55)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 34))) (.mul (.atom (.ref 110 55)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 101 50)) (.atom (.ref 101 50))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 142 6))) (.mul (.atom (.ref 110 55)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 116 57))) (.mul (.atom (.ref 110 55)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 142 12))) (.mul (.atom (.ref 110 55)) (.atom (.ref 142 11)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 57))) (.mul (.atom (.ref 110 55)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 21))) (.mul (.atom (.ref 110 55)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 55)) (.atom (.ref 141 29))) (.mul (.atom (.ref 110 55)) (.atom (.ref 141 28)))) (.nat 2)),
  (.div (.add (.atom (.ref 101 51)) (.atom (.ref 101 51))) (.nat 2)), (.div (.add (.atom (.ref 101 52)) (.atom (.ref 101 52))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 116 54))) (.mul (.atom (.ref 106 34)) (.atom (.ref 116 55)))) (.nat 2)),
  (.div (.add (.atom (.ref 101 53)) (.atom (.ref 101 53))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 142 9))) (.mul (.atom (.ref 106 34)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 116 59))) (.mul (.atom (.ref 106 34)) (.atom (.ref 116 60)))) (.nat 2)),
  (.div (.add (.atom (.ref 101 54)) (.atom (.ref 101 54))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 54))) (.mul (.atom (.ref 106 34)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 113 5))) (.mul (.atom (.ref 106 34)) (.atom (.ref 113 6)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 58))) (.mul (.atom (.ref 106 34)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 101 55)) (.atom (.ref 101 55))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 18))) (.mul (.atom (.ref 106 34)) (.atom (.ref 141 19)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 116 63))) (.mul (.atom (.ref 106 34)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 22))) (.mul (.atom (.ref 106 34)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 61))) (.mul (.atom (.ref 106 34)) (.atom (.ref 141 62)))) (.nat 2)),
  (.div (.add (.atom (.ref 101 56)) (.atom (.ref 101 56))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 27))) (.mul (.atom (.ref 106 34)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 115 1))) (.mul (.atom (.ref 106 34)) (.atom (.ref 115 2)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 30))) (.mul (.atom (.ref 106 34)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 63))) (.mul (.atom (.ref 106 34)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 34))) (.mul (.atom (.ref 106 34)) (.atom (.ref 141 35)))) (.nat 2)),
  (.div (.add (.atom (.ref 101 57)) (.atom (.ref 101 57))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 142 6))) (.mul (.atom (.ref 106 34)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 116 57))) (.mul (.atom (.ref 106 34)) (.atom (.ref 116 58)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 142 12))) (.mul (.atom (.ref 106 34)) (.atom (.ref 142 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 57))) (.mul (.atom (.ref 106 34)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 21))) (.mul (.atom (.ref 106 34)) (.atom (.ref 141 20)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 106 34)) (.atom (.ref 141 29))) (.mul (.atom (.ref 106 34)) (.atom (.ref 141 28)))) (.nat 2)), (.div (.add (.atom (.ref 101 58)) (.atom (.ref 101 58))) (.nat 2)), (.div (.add (.atom (.ref 113 13)) (.atom (.ref 113 13))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 116 54))) (.mul (.atom (.ref 126 4)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 106 35)) (.atom (.ref 106 35))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 142 9))) (.mul (.atom (.ref 126 4)) (.atom (.ref 142 10)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 116 59))) (.mul (.atom (.ref 126 4)) (.atom (.ref 116 60)))) (.nat 2)), (.div (.add (.atom (.ref 113 14)) (.atom (.ref 113 14))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 54))) (.mul (.atom (.ref 126 4)) (.atom (.ref 141 55)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 113 5))) (.mul (.atom (.ref 126 4)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 58))) (.mul (.atom (.ref 126 4)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 113 15)) (.atom (.ref 113 15))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 18))) (.mul (.atom (.ref 126 4)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 116 63))) (.mul (.atom (.ref 126 4)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 22))) (.mul (.atom (.ref 126 4)) (.atom (.ref 141 23)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 61))) (.mul (.atom (.ref 126 4)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 113 16)) (.atom (.ref 113 16))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 27))) (.mul (.atom (.ref 126 4)) (.atom (.ref 147 10)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 115 1))) (.mul (.atom (.ref 126 4)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 30))) (.mul (.atom (.ref 126 4)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 63))) (.mul (.atom (.ref 126 4)) (.atom (.ref 140 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 34))) (.mul (.atom (.ref 126 4)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 113 17)) (.atom (.ref 113 17))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 142 6))) (.mul (.atom (.ref 126 4)) (.atom (.ref 142 7)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 116 57))) (.mul (.atom (.ref 126 4)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 142 12))) (.mul (.atom (.ref 126 4)) (.atom (.ref 142 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 57))) (.mul (.atom (.ref 126 4)) (.atom (.ref 141 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 21))) (.mul (.atom (.ref 126 4)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 4)) (.atom (.ref 141 29))) (.mul (.atom (.ref 126 4)) (.atom (.ref 141 28)))) (.nat 2)), (.div (.add (.atom (.ref 113 18)) (.atom (.ref 113 18))) (.nat 2)),
  (.div (.add (.atom (.ref 113 19)) (.atom (.ref 113 19))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 116 54))) (.mul (.atom (.ref 126 5)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 106 36)) (.atom (.ref 106 36))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 142 9))) (.mul (.atom (.ref 126 5)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 116 59))) (.mul (.atom (.ref 126 5)) (.atom (.ref 116 60)))) (.nat 2)), (.div (.add (.atom (.ref 113 20)) (.atom (.ref 113 20))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 54))) (.mul (.atom (.ref 126 5)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 113 5))) (.mul (.atom (.ref 126 5)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 58))) (.mul (.atom (.ref 126 5)) (.atom (.ref 141 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 113 21)) (.atom (.ref 113 21))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 18))) (.mul (.atom (.ref 126 5)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 116 63))) (.mul (.atom (.ref 126 5)) (.atom (.ref 115 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 22))) (.mul (.atom (.ref 126 5)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 61))) (.mul (.atom (.ref 126 5)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 113 22)) (.atom (.ref 113 22))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 27))) (.mul (.atom (.ref 126 5)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 115 1))) (.mul (.atom (.ref 126 5)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 30))) (.mul (.atom (.ref 126 5)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 63))) (.mul (.atom (.ref 126 5)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 34))) (.mul (.atom (.ref 126 5)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 113 23)) (.atom (.ref 113 23))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 142 6))) (.mul (.atom (.ref 126 5)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 116 57))) (.mul (.atom (.ref 126 5)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 142 12))) (.mul (.atom (.ref 126 5)) (.atom (.ref 142 11)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 57))) (.mul (.atom (.ref 126 5)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 21))) (.mul (.atom (.ref 126 5)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 5)) (.atom (.ref 141 29))) (.mul (.atom (.ref 126 5)) (.atom (.ref 141 28)))) (.nat 2)),
  (.div (.add (.atom (.ref 113 24)) (.atom (.ref 113 24))) (.nat 2)), (.div (.add (.atom (.ref 132 59)) (.atom (.ref 132 59))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 116 54))) (.mul (.atom (.input 612)) (.atom (.ref 116 55)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 37)) (.atom (.ref 106 37))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 142 9))) (.mul (.atom (.input 612)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 116 59))) (.atom (.ref 106 20))) (.nat 2)),
  (.div (.add (.atom (.ref 132 60)) (.atom (.ref 132 60))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 54))) (.mul (.atom (.input 612)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 113 5))) (.mul (.atom (.input 612)) (.atom (.ref 113 6)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 58))) (.mul (.atom (.input 612)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 132 61)) (.atom (.ref 132 61))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 18))) (.mul (.atom (.input 612)) (.atom (.ref 141 19)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 116 63))) (.mul (.atom (.input 612)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 22))) (.mul (.atom (.input 612)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 61))) (.mul (.atom (.input 612)) (.atom (.ref 141 62)))) (.nat 2)),
  (.div (.add (.atom (.ref 132 62)) (.atom (.ref 132 62))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 27))) (.mul (.atom (.input 612)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 115 1))) (.mul (.atom (.input 612)) (.atom (.ref 115 2)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 30))) (.mul (.atom (.input 612)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 63))) (.mul (.atom (.input 612)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 34))) (.mul (.atom (.input 612)) (.atom (.ref 141 35)))) (.nat 2)),
  (.div (.add (.atom (.ref 132 63)) (.atom (.ref 132 63))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 142 6))) (.mul (.atom (.input 612)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 116 57))) (.atom (.ref 106 21))) (.nat 2)),
  (.div (.add (.atom (.ref 132 44)) (.mul (.atom (.input 612)) (.atom (.ref 142 11)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 57))) (.mul (.atom (.input 612)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 21))) (.mul (.atom (.input 612)) (.atom (.ref 141 20)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 612)) (.atom (.ref 141 29))) (.mul (.atom (.input 612)) (.atom (.ref 141 28)))) (.nat 2)), (.div (.add (.atom (.ref 131 0)) (.atom (.ref 131 0))) (.nat 2))]

theorem tracePiece50Out_ok : run syntaxOps syntaxTable tracePiece50Out =
    tracePiece50.map unroll := by code_refl

def tracePiece58Out : List Step := [
  (.div (.add (.atom (.ref 131 1)) (.atom (.ref 131 1))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 116 54))) (.mul (.atom (.input 613)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 106 38)) (.atom (.ref 106 38))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 142 9))) (.mul (.atom (.input 613)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 116 59))) (.atom (.ref 106 23))) (.nat 2)), (.div (.add (.atom (.ref 131 2)) (.atom (.ref 131 2))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 54))) (.mul (.atom (.input 613)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 113 5))) (.mul (.atom (.input 613)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 58))) (.mul (.atom (.input 613)) (.atom (.ref 141 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 131 3)) (.atom (.ref 131 3))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 18))) (.mul (.atom (.input 613)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 116 63))) (.mul (.atom (.input 613)) (.atom (.ref 115 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 22))) (.mul (.atom (.input 613)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 61))) (.mul (.atom (.input 613)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 131 4)) (.atom (.ref 131 4))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 27))) (.mul (.atom (.input 613)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 115 1))) (.mul (.atom (.input 613)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 30))) (.mul (.atom (.input 613)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 63))) (.mul (.atom (.input 613)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 34))) (.mul (.atom (.input 613)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 131 5)) (.atom (.ref 131 5))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 142 6))) (.mul (.atom (.input 613)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 116 57))) (.atom (.ref 106 24))) (.nat 2)), (.div (.add (.atom (.ref 132 50)) (.mul (.atom (.input 613)) (.atom (.ref 142 11)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 57))) (.mul (.atom (.input 613)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 21))) (.mul (.atom (.input 613)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.input 613)) (.atom (.ref 141 29))) (.mul (.atom (.input 613)) (.atom (.ref 141 28)))) (.nat 2)),
  (.div (.add (.atom (.ref 131 6)) (.atom (.ref 131 6))) (.nat 2)), (.div (.add (.atom (.ref 131 7)) (.atom (.ref 131 7))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 116 54))) (.mul (.atom (.ref 142 51)) (.atom (.ref 116 55)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 39)) (.atom (.ref 106 39))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 142 9))) (.mul (.atom (.ref 142 51)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 116 59))) (.mul (.atom (.ref 142 51)) (.atom (.ref 116 60)))) (.nat 2)),
  (.div (.add (.atom (.ref 131 8)) (.atom (.ref 131 8))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 54))) (.mul (.atom (.ref 142 51)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 113 5))) (.mul (.atom (.ref 142 51)) (.atom (.ref 113 6)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 58))) (.mul (.atom (.ref 142 51)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 131 9)) (.atom (.ref 131 9))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 18))) (.mul (.atom (.ref 142 51)) (.atom (.ref 141 19)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 116 63))) (.mul (.atom (.ref 142 51)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 22))) (.mul (.atom (.ref 142 51)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 61))) (.mul (.atom (.ref 142 51)) (.atom (.ref 141 62)))) (.nat 2)),
  (.div (.add (.atom (.ref 131 10)) (.atom (.ref 131 10))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 27))) (.mul (.atom (.ref 142 51)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 115 1))) (.mul (.atom (.ref 142 51)) (.atom (.ref 115 2)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 30))) (.mul (.atom (.ref 142 51)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 63))) (.mul (.atom (.ref 142 51)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 34))) (.mul (.atom (.ref 142 51)) (.atom (.ref 141 35)))) (.nat 2)),
  (.div (.add (.atom (.ref 131 11)) (.atom (.ref 131 11))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 142 6))) (.mul (.atom (.ref 142 51)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 116 57))) (.mul (.atom (.ref 142 51)) (.atom (.ref 116 58)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 142 12))) (.mul (.atom (.ref 142 51)) (.atom (.ref 142 11)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 57))) (.mul (.atom (.ref 142 51)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 21))) (.mul (.atom (.ref 142 51)) (.atom (.ref 141 20)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 51)) (.atom (.ref 141 29))) (.mul (.atom (.ref 142 51)) (.atom (.ref 141 28)))) (.nat 2)), (.div (.add (.atom (.ref 131 12)) (.atom (.ref 131 12))) (.nat 2)), (.atom (.ref 127 48)),
  (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 116 54))) (.mul (.atom (.ref 142 39)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 106 40)) (.atom (.ref 106 40))) (.nat 2)), (.atom (.ref 133 10)),
  (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 116 59))) (.mul (.atom (.ref 142 39)) (.atom (.ref 116 60)))) (.nat 2)), (.atom (.ref 127 50)), (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 54))) (.mul (.atom (.ref 142 39)) (.atom (.ref 141 55)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 113 5))) (.mul (.atom (.ref 142 39)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 58))) (.mul (.atom (.ref 142 39)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 131 13)) (.atom (.ref 131 13))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 18))) (.mul (.atom (.ref 142 39)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 116 63))) (.mul (.atom (.ref 142 39)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 22))) (.mul (.atom (.ref 142 39)) (.atom (.ref 141 23)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 61))) (.mul (.atom (.ref 142 39)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 131 14)) (.atom (.ref 131 14))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 27))) (.mul (.atom (.ref 142 39)) (.atom (.ref 147 10)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 115 1))) (.mul (.atom (.ref 142 39)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 30))) (.mul (.atom (.ref 142 39)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 63))) (.mul (.atom (.ref 142 39)) (.atom (.ref 140 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 34))) (.mul (.atom (.ref 142 39)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 131 15)) (.atom (.ref 131 15))) (.nat 2)), (.atom (.ref 133 8)),
  (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 116 57))) (.mul (.atom (.ref 142 39)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.atom (.ref 133 12)) (.atom (.ref 133 11))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 57))) (.mul (.atom (.ref 142 39)) (.atom (.ref 141 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 21))) (.mul (.atom (.ref 142 39)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 39)) (.atom (.ref 141 29))) (.mul (.atom (.ref 142 39)) (.atom (.ref 141 28)))) (.nat 2)), (.atom (.ref 127 49)),
  (.atom (.ref 127 51)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 116 54))) (.mul (.atom (.ref 142 40)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 106 41)) (.atom (.ref 106 41))) (.nat 2)),
  (.atom (.ref 133 17)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 116 59))) (.mul (.atom (.ref 142 40)) (.atom (.ref 116 60)))) (.nat 2)), (.atom (.ref 127 53)),
  (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 54))) (.mul (.atom (.ref 142 40)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 113 5))) (.mul (.atom (.ref 142 40)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 58))) (.mul (.atom (.ref 142 40)) (.atom (.ref 141 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 131 16)) (.atom (.ref 131 16))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 18))) (.mul (.atom (.ref 142 40)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 116 63))) (.mul (.atom (.ref 142 40)) (.atom (.ref 115 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 22))) (.mul (.atom (.ref 142 40)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 61))) (.mul (.atom (.ref 142 40)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 131 17)) (.atom (.ref 131 17))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 27))) (.mul (.atom (.ref 142 40)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 115 1))) (.mul (.atom (.ref 142 40)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 30))) (.mul (.atom (.ref 142 40)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 63))) (.mul (.atom (.ref 142 40)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 34))) (.mul (.atom (.ref 142 40)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 131 18)) (.atom (.ref 131 18))) (.nat 2)),
  (.atom (.ref 133 15)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 116 57))) (.mul (.atom (.ref 142 40)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.atom (.ref 133 19)) (.atom (.ref 133 18))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 57))) (.mul (.atom (.ref 142 40)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 21))) (.mul (.atom (.ref 142 40)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 40)) (.atom (.ref 141 29))) (.mul (.atom (.ref 142 40)) (.atom (.ref 141 28)))) (.nat 2)),
  (.atom (.ref 127 52)), (.atom (.ref 127 57)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 116 54))) (.mul (.atom (.ref 142 41)) (.atom (.ref 116 55)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 42)) (.atom (.ref 106 42))) (.nat 2)), (.atom (.ref 133 25)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 116 59))) (.mul (.atom (.ref 142 41)) (.atom (.ref 116 60)))) (.nat 2)),
  (.atom (.ref 127 59)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 54))) (.mul (.atom (.ref 142 41)) (.atom (.ref 141 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 113 5))) (.mul (.atom (.ref 142 41)) (.atom (.ref 113 6)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 58))) (.mul (.atom (.ref 142 41)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 131 19)) (.atom (.ref 131 19))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 18))) (.mul (.atom (.ref 142 41)) (.atom (.ref 141 19)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 116 63))) (.mul (.atom (.ref 142 41)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 22))) (.mul (.atom (.ref 142 41)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 61))) (.mul (.atom (.ref 142 41)) (.atom (.ref 141 62)))) (.nat 2)),
  (.div (.add (.atom (.ref 131 20)) (.atom (.ref 131 20))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 27))) (.mul (.atom (.ref 142 41)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 115 1))) (.mul (.atom (.ref 142 41)) (.atom (.ref 115 2)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 30))) (.mul (.atom (.ref 142 41)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 63))) (.mul (.atom (.ref 142 41)) (.atom (.ref 140 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 34))) (.mul (.atom (.ref 142 41)) (.atom (.ref 141 35)))) (.nat 2)),
  (.div (.add (.atom (.ref 131 21)) (.atom (.ref 131 21))) (.nat 2)), (.atom (.ref 133 23)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 116 57))) (.mul (.atom (.ref 142 41)) (.atom (.ref 116 58)))) (.nat 2)),
  (.div (.add (.atom (.ref 133 27)) (.atom (.ref 133 26))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 57))) (.mul (.atom (.ref 142 41)) (.atom (.ref 141 56)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 21))) (.mul (.atom (.ref 142 41)) (.atom (.ref 141 20)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 41)) (.atom (.ref 141 29))) (.mul (.atom (.ref 142 41)) (.atom (.ref 141 28)))) (.nat 2)), (.atom (.ref 127 58)), (.atom (.ref 127 60)),
  (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 116 54))) (.mul (.atom (.ref 142 42)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 106 43)) (.atom (.ref 106 43))) (.nat 2)), (.atom (.ref 133 32)),
  (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 116 59))) (.mul (.atom (.ref 142 42)) (.atom (.ref 116 60)))) (.nat 2)), (.atom (.ref 127 62)), (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 54))) (.mul (.atom (.ref 142 42)) (.atom (.ref 141 55)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 113 5))) (.mul (.atom (.ref 142 42)) (.atom (.ref 113 6)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 58))) (.mul (.atom (.ref 142 42)) (.atom (.ref 141 59)))) (.nat 2)), (.div (.add (.atom (.ref 131 22)) (.atom (.ref 131 22))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 18))) (.mul (.atom (.ref 142 42)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 116 63))) (.mul (.atom (.ref 142 42)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 22))) (.mul (.atom (.ref 142 42)) (.atom (.ref 141 23)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 61))) (.mul (.atom (.ref 142 42)) (.atom (.ref 141 62)))) (.nat 2)), (.div (.add (.atom (.ref 131 23)) (.atom (.ref 131 23))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 27))) (.mul (.atom (.ref 142 42)) (.atom (.ref 147 10)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 115 1))) (.mul (.atom (.ref 142 42)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 30))) (.mul (.atom (.ref 142 42)) (.atom (.ref 141 31)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 63))) (.mul (.atom (.ref 142 42)) (.atom (.ref 140 0)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 34))) (.mul (.atom (.ref 142 42)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 131 24)) (.atom (.ref 131 24))) (.nat 2)), (.atom (.ref 133 30)),
  (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 116 57))) (.mul (.atom (.ref 142 42)) (.atom (.ref 116 58)))) (.nat 2)), (.div (.add (.atom (.ref 133 34)) (.atom (.ref 133 33))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 57))) (.mul (.atom (.ref 142 42)) (.atom (.ref 141 56)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 21))) (.mul (.atom (.ref 142 42)) (.atom (.ref 141 20)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 142 42)) (.atom (.ref 141 29))) (.mul (.atom (.ref 142 42)) (.atom (.ref 141 28)))) (.nat 2)), (.atom (.ref 127 61)),
  (.div (.add (.atom (.ref 122 44)) (.atom (.ref 122 44))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 142 6))) (.mul (.atom (.ref 131 25)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.atom (.ref 122 45)) (.atom (.ref 122 45))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 142 9))) (.mul (.atom (.ref 131 25)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 142 11))) (.mul (.atom (.ref 131 25)) (.atom (.ref 142 12)))) (.nat 2)), (.div (.add (.atom (.ref 122 46)) (.atom (.ref 122 46))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 116 54))) (.mul (.atom (.ref 131 25)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 116 58))) (.mul (.atom (.ref 131 25)) (.atom (.ref 116 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 116 60))) (.mul (.atom (.ref 131 25)) (.atom (.ref 116 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 44)) (.atom (.ref 106 44))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 141 18))) (.mul (.atom (.ref 131 25)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 141 20))) (.mul (.atom (.ref 131 25)) (.atom (.ref 141 21)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 141 22))) (.mul (.atom (.ref 131 25)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 116 63))) (.mul (.atom (.ref 131 25)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.atom (.ref 122 47)) (.atom (.ref 122 47))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 141 27))) (.mul (.atom (.ref 131 25)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 141 28))) (.mul (.atom (.ref 131 25)) (.atom (.ref 141 29)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 141 30))) (.mul (.atom (.ref 131 25)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 115 1))) (.mul (.atom (.ref 131 25)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 25)) (.atom (.ref 141 34))) (.mul (.atom (.ref 131 25)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 122 48)) (.atom (.ref 122 48))) (.nat 2)),
  (.div (.add (.atom (.ref 122 49)) (.atom (.ref 122 49))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 142 6))) (.mul (.atom (.ref 131 26)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.atom (.ref 122 50)) (.atom (.ref 122 50))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 142 9))) (.mul (.atom (.ref 131 26)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 142 11))) (.mul (.atom (.ref 131 26)) (.atom (.ref 142 12)))) (.nat 2)), (.div (.add (.atom (.ref 122 51)) (.atom (.ref 122 51))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 116 54))) (.mul (.atom (.ref 131 26)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 116 58))) (.mul (.atom (.ref 131 26)) (.atom (.ref 116 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 116 60))) (.mul (.atom (.ref 131 26)) (.atom (.ref 116 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 45)) (.atom (.ref 106 45))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 141 18))) (.mul (.atom (.ref 131 26)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 141 20))) (.mul (.atom (.ref 131 26)) (.atom (.ref 141 21)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 141 22))) (.mul (.atom (.ref 131 26)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 116 63))) (.mul (.atom (.ref 131 26)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.atom (.ref 122 52)) (.atom (.ref 122 52))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 141 27))) (.mul (.atom (.ref 131 26)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 141 28))) (.mul (.atom (.ref 131 26)) (.atom (.ref 141 29)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 141 30))) (.mul (.atom (.ref 131 26)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 115 1))) (.mul (.atom (.ref 131 26)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 131 26)) (.atom (.ref 141 34))) (.mul (.atom (.ref 131 26)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 122 53)) (.atom (.ref 122 53))) (.nat 2))]

theorem tracePiece58Out_ok : run syntaxOps syntaxTable tracePiece58Out =
    tracePiece58.map unroll := by code_refl

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeOut13

/- Erdos1020General/TapeOut14.lean -/
section FileTapeOut14
/-! Check the output expressions against the original terms in order. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

def tracePiece66Out : List Step := [
  (.div (.add (.atom (.ref 131 27)) (.atom (.ref 131 27))) (.nat 2)), (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 142 6))) (.mul (.atom (.ref 148 16)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.atom (.ref 131 28)) (.atom (.ref 131 28))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 142 9))) (.mul (.atom (.ref 148 16)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 142 11))) (.mul (.atom (.ref 148 16)) (.atom (.ref 142 12)))) (.nat 2)), (.div (.add (.atom (.ref 131 29)) (.atom (.ref 131 29))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 116 54))) (.mul (.atom (.ref 148 16)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 116 58))) (.mul (.atom (.ref 148 16)) (.atom (.ref 116 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 116 60))) (.mul (.atom (.ref 148 16)) (.atom (.ref 116 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 46)) (.atom (.ref 106 46))) (.nat 2)), (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 141 18))) (.mul (.atom (.ref 148 16)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 141 20))) (.mul (.atom (.ref 148 16)) (.atom (.ref 141 21)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 141 22))) (.mul (.atom (.ref 148 16)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 116 63))) (.mul (.atom (.ref 148 16)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.atom (.ref 131 30)) (.atom (.ref 131 30))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 141 27))) (.mul (.atom (.ref 148 16)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 141 28))) (.mul (.atom (.ref 148 16)) (.atom (.ref 141 29)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 141 30))) (.mul (.atom (.ref 148 16)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 115 1))) (.mul (.atom (.ref 148 16)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 148 16)) (.atom (.ref 141 34))) (.mul (.atom (.ref 148 16)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 131 31)) (.atom (.ref 131 31))) (.nat 2)),
  (.div (.add (.atom (.ref 131 32)) (.atom (.ref 131 32))) (.nat 2)), (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 142 6))) (.mul (.atom (.input 608)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.atom (.ref 131 33)) (.atom (.ref 131 33))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 142 9))) (.mul (.atom (.input 608)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 142 11))) (.atom (.ref 132 38))) (.nat 2)), (.div (.add (.atom (.ref 131 34)) (.atom (.ref 131 34))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 116 54))) (.mul (.atom (.input 608)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.atom (.ref 106 15)) (.mul (.atom (.input 608)) (.atom (.ref 116 57)))) (.nat 2)), (.div (.add (.atom (.ref 106 12)) (.mul (.atom (.input 608)) (.atom (.ref 116 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 47)) (.atom (.ref 106 47))) (.nat 2)), (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 141 18))) (.mul (.atom (.input 608)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 141 20))) (.mul (.atom (.input 608)) (.atom (.ref 141 21)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 141 22))) (.mul (.atom (.input 608)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 116 63))) (.mul (.atom (.input 608)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.atom (.ref 131 35)) (.atom (.ref 131 35))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 141 27))) (.mul (.atom (.input 608)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 141 28))) (.mul (.atom (.input 608)) (.atom (.ref 141 29)))) (.nat 2)), (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 141 30))) (.mul (.atom (.input 608)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 115 1))) (.mul (.atom (.input 608)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.input 608)) (.atom (.ref 141 34))) (.mul (.atom (.input 608)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 131 36)) (.atom (.ref 131 36))) (.nat 2)),
  (.div (.add (.atom (.ref 101 59)) (.atom (.ref 101 59))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 142 6))) (.mul (.atom (.ref 110 53)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.atom (.ref 101 60)) (.atom (.ref 101 60))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 142 9))) (.mul (.atom (.ref 110 53)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 142 11))) (.mul (.atom (.ref 110 53)) (.atom (.ref 142 12)))) (.nat 2)), (.div (.add (.atom (.ref 101 61)) (.atom (.ref 101 61))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 116 54))) (.mul (.atom (.ref 110 53)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 116 58))) (.mul (.atom (.ref 110 53)) (.atom (.ref 116 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 116 60))) (.mul (.atom (.ref 110 53)) (.atom (.ref 116 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 101 62)) (.atom (.ref 101 62))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 141 18))) (.mul (.atom (.ref 110 53)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 141 20))) (.mul (.atom (.ref 110 53)) (.atom (.ref 141 21)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 141 22))) (.mul (.atom (.ref 110 53)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 116 63))) (.mul (.atom (.ref 110 53)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.atom (.ref 101 63)) (.atom (.ref 101 63))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 141 27))) (.mul (.atom (.ref 110 53)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 141 28))) (.mul (.atom (.ref 110 53)) (.atom (.ref 141 29)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 141 30))) (.mul (.atom (.ref 110 53)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 115 1))) (.mul (.atom (.ref 110 53)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 110 53)) (.atom (.ref 141 34))) (.mul (.atom (.ref 110 53)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 100 0)) (.atom (.ref 100 0))) (.nat 2)),
  (.div (.add (.atom (.ref 113 25)) (.atom (.ref 113 25))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 142 6))) (.mul (.atom (.ref 126 11)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.atom (.ref 113 26)) (.atom (.ref 113 26))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 142 9))) (.mul (.atom (.ref 126 11)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 142 11))) (.mul (.atom (.ref 126 11)) (.atom (.ref 142 12)))) (.nat 2)), (.div (.add (.atom (.ref 113 27)) (.atom (.ref 113 27))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 116 54))) (.mul (.atom (.ref 126 11)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 116 58))) (.mul (.atom (.ref 126 11)) (.atom (.ref 116 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 116 60))) (.mul (.atom (.ref 126 11)) (.atom (.ref 116 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 48)) (.atom (.ref 106 48))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 141 18))) (.mul (.atom (.ref 126 11)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 141 20))) (.mul (.atom (.ref 126 11)) (.atom (.ref 141 21)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 141 22))) (.mul (.atom (.ref 126 11)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 116 63))) (.mul (.atom (.ref 126 11)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.atom (.ref 113 28)) (.atom (.ref 113 28))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 141 27))) (.mul (.atom (.ref 126 11)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 141 28))) (.mul (.atom (.ref 126 11)) (.atom (.ref 141 29)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 141 30))) (.mul (.atom (.ref 126 11)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 115 1))) (.mul (.atom (.ref 126 11)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 126 11)) (.atom (.ref 141 34))) (.mul (.atom (.ref 126 11)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 113 29)) (.atom (.ref 113 29))) (.nat 2)),
  (.div (.add (.atom (.ref 106 49)) (.atom (.ref 106 49))) (.nat 2)), (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 142 6))) (.mul (.atom (.ref 113 30)) (.atom (.ref 142 7)))) (.nat 2)), (.div (.add (.atom (.ref 106 50)) (.atom (.ref 106 50))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 142 9))) (.mul (.atom (.ref 113 30)) (.atom (.ref 142 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 142 11))) (.mul (.atom (.ref 113 30)) (.atom (.ref 142 12)))) (.nat 2)), (.div (.add (.atom (.ref 106 51)) (.atom (.ref 106 51))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 116 54))) (.mul (.atom (.ref 113 30)) (.atom (.ref 116 55)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 116 58))) (.mul (.atom (.ref 113 30)) (.atom (.ref 116 57)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 116 60))) (.mul (.atom (.ref 113 30)) (.atom (.ref 116 59)))) (.nat 2)),
  (.div (.add (.atom (.ref 106 52)) (.atom (.ref 106 52))) (.nat 2)), (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 141 18))) (.mul (.atom (.ref 113 30)) (.atom (.ref 141 19)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 141 20))) (.mul (.atom (.ref 113 30)) (.atom (.ref 141 21)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 141 22))) (.mul (.atom (.ref 113 30)) (.atom (.ref 141 23)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 116 63))) (.mul (.atom (.ref 113 30)) (.atom (.ref 115 0)))) (.nat 2)), (.div (.add (.atom (.ref 106 53)) (.atom (.ref 106 53))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 141 27))) (.mul (.atom (.ref 113 30)) (.atom (.ref 147 10)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 141 28))) (.mul (.atom (.ref 113 30)) (.atom (.ref 141 29)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 141 30))) (.mul (.atom (.ref 113 30)) (.atom (.ref 141 31)))) (.nat 2)),
  (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 115 1))) (.mul (.atom (.ref 113 30)) (.atom (.ref 115 2)))) (.nat 2)), (.div (.add (.mul (.atom (.ref 113 30)) (.atom (.ref 141 34))) (.mul (.atom (.ref 113 30)) (.atom (.ref 141 35)))) (.nat 2)), (.div (.add (.atom (.ref 106 54)) (.atom (.ref 106 54))) (.nat 2))]

theorem tracePiece66Out_ok : run syntaxOps syntaxTable tracePiece66Out =
    tracePiece66.map unroll := by code_refl

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeOut14

/- Erdos1020General/TapeOutputs.lean -/
section FileTapeOutputs
/-! Join the checked segments of the two lower triangles. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000

theorem run_append {α : Type} (a : Ops α) (e : Store α) (l t : List Step) :
    run a e (l ++ t) = run a e l ++ run a e t := List.map_append

def baseDataOut : List Step :=
  basePiece0Out ++
  basePiece8Out ++
  basePiece9Out ++
  basePiece10Out ++
  basePiece11Out ++
  basePiece12Out ++
  basePiece13Out ++
  basePiece14Out ++
  basePiece15Out ++
  basePiece16Out ++
  basePiece17Out ++
  basePiece23Out

theorem baseDataOut_ok : run syntaxOps syntaxTable baseDataOut =
    baseData.map unroll := by
  simp only [baseDataOut,baseData,List.map_append,run_append,
    basePiece0Out_ok,
    basePiece8Out_ok,
    basePiece9Out_ok,
    basePiece10Out_ok,
    basePiece11Out_ok,
    basePiece12Out_ok,
    basePiece13Out_ok,
    basePiece14Out_ok,
    basePiece15Out_ok,
    basePiece16Out_ok,
    basePiece17Out_ok,
    basePiece23Out_ok]

def traceDataOut : List Step :=
  tracePiece0Out ++
  tracePiece23Out ++
  tracePiece25Out ++
  tracePiece27Out ++
  tracePiece29Out ++
  tracePiece31Out ++
  tracePiece33Out ++
  tracePiece34Out ++
  tracePiece35Out ++
  tracePiece37Out ++
  tracePiece39Out ++
  tracePiece41Out ++
  tracePiece42Out ++
  tracePiece43Out ++
  tracePiece44Out ++
  tracePiece45Out ++
  tracePiece50Out ++
  tracePiece58Out ++
  tracePiece66Out

theorem traceDataOut_ok : run syntaxOps syntaxTable traceDataOut =
    traceData.map unroll := by
  simp only [traceDataOut,traceData,List.map_append,run_append,
    tracePiece0Out_ok,
    tracePiece23Out_ok,
    tracePiece25Out_ok,
    tracePiece27Out_ok,
    tracePiece29Out_ok,
    tracePiece31Out_ok,
    tracePiece33Out_ok,
    tracePiece34Out_ok,
    tracePiece35Out_ok,
    tracePiece37Out_ok,
    tracePiece39Out_ok,
    tracePiece41Out_ok,
    tracePiece42Out_ok,
    tracePiece43Out_ok,
    tracePiece44Out_ok,
    tracePiece45Out_ok,
    tracePiece50Out_ok,
    tracePiece58Out_ok,
    tracePiece66Out_ok]

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeOutputs

/- Erdos1020General/TapeReady.lean -/
section FileTapeReady
/-! Apply any sound arithmetic to the full ordered list of rows. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
open Erdos1020.Domains Parameters
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

/-- The extra scalar inequalities use the column index directly. -/
def supplement (A : Ops α) (col : ℕ → α) (m r : ℕ) (z : Region) :=
  if m+1 ≤ 4 then [] else
    (priority (marked z)).flatMap fun i =>
      let q := A.nat ((fees (m+1) r z)[i]?.getD 0)
      [A.sub q (col i), A.add q (col i)]

def matrix (A : Ops α) (col : ℕ → α) (m r : ℕ) (z : Region) :=
  let e := build A fullScript
  run A e eqRowsOut ++ run A e baseRowsOut ++
    (if marked z then run A e traceRowsOut else []) ++ supplement A col m r z ++
    run A e baseDataOut ++ (if marked z then run A e traceDataOut else [])

variable {A : Ops α} {R : α → ℝ → Prop} {f : Key → ℝ} {col : ℕ → α}

theorem concat {a b : List α} {c d : List β} {P : α → β → Prop}
    (h : List.Forall₂ P a c) (g : List.Forall₂ P b d) :
    List.Forall₂ P (a++b) (c++d) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

theorem skipIf {a : List α} {b : List β} {P : α → β → Prop}
    (j : Bool) (h : List.Forall₂ P a b) :
    List.Forall₂ P (if j then a else []) (if j then b else []) := by
  cases j
  · exact .nil
  exact h

theorem supplement_ok {s : Scalar → ℝ} (h : Sound A R s f)
    (hc : ∀ i, R (col i) (coordinate m z f i)) :
    List.Forall₂ R (supplement A col m r z) (bounds m r z f) := by
  unfold supplement bounds
  split
  · exact .nil
  induction priority (marked z) with
  | nil => exact .nil
  | cons i l ih =>
    simp only [List.flatMap_cons]
    apply concat _ ih
    exact .cons (h.sub (h.nat _) (hc i)) (.cons (h.add (h.nat _) (hc i)) .nil)

theorem matrix_ok (h : Sound A R (numeric (Wire.source m r) (Wire.area m r) z) f)
    (hc : ∀ i, R (col i) (coordinate m z f i)) :
    List.Forall₂ R (matrix A col m r z) (program m r z f) := by
  exact concat (concat (concat (concat
      (concat (compiled h eqRowsOut_ok) (compiled h baseRowsOut_ok))
      (skipIf (marked z) (compiled h traceRowsOut_ok)))
      (supplement_ok h hc)) (compiled h baseDataOut_ok))
      (skipIf (marked z) (compiled h traceDataOut_ok))

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeReady

/- Erdos1020General/SymbolMatrix.lean -/
section FileSymbolMatrix
/-! Verify the sparse row list computed by the arithmetic program. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

def sequence (k : ℕ) (z : Region) : List ℕ :=
  if k ≤ 4 then (if marked z then starBaseIDs else bulkBaseIDs)
  else if marked z then starWideIDs else bulkWideIDs

def products (k : ℕ) (z : Region) := (sequence k z).map letters

theorem decoded (k : ℕ) (z : Region) :
    (products k z).map decode = order k z := by
  unfold order products sequence
  split_ifs
  · exact starBase_words
  · exact bulkBase_words
  · exact starWide_words
  exact bulkWide_words

def wordAt (k : ℕ) (z : Region) (i : ℕ) : Word :=
  ((products k z)[i]?.getD [])

def column (k : ℕ) (z : Region) (i : ℕ) : Input :=
  some (Form.atom (sorted (wordAt k z i)))

theorem at_decode (k : ℕ) (z : Region) (i : ℕ) :
    decode (wordAt k z i) = rowAt (order k z) i := by
  rw [← decoded,rowAt,wordAt,List.getElem?_map]
  cases (products k z)[i]? <;> rfl

theorem column_ok (s : Point) (f : Key → ℝ) (i : ℕ) :
    Holds s Gate.bank f (column (m+1) z i) (coordinate m z f i) := by
  rw [column,Holds.some_iff,Form.eval_atom,eval_sorted,coordinate,← at_decode]
  simp [decode,evalWord,Function.comp_def]

/-- Result of collecting terms in every row. The count of unknown divisions
must be zero for this to return a list of coefficient forms. -/
def table (m r : ℕ) (z : Region) : List Input :=
  Tape.matrix (arithmetic (Wire.area m r) z) (column (m+1) z) m r z

noncomputable def actual (m r : ℕ) : Point :=
  let s := Wire.source m r
  ⟨s,(s.B-s.b)*s.m⟩

theorem table_ok (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) (f : Key → ℝ) :
    List.Forall₂ (Holds (actual m r) Gate.bank f) (table m r z) (program m r z f) :=
  Tape.matrix_ok (arithmetic_ok (s := actual m r) (Wire.safe hm hr) (Wire.area m r) z f)
    (column_ok _ _)

def assemble (l : List Input) : Option (List Form) := l.mapM id

theorem assemble_ok {s : Point} {D : Bank} {f : Key → ℝ}
    {l : List Input} {t : List ℝ} {a : List Form}
    (h : List.Forall₂ (Holds s D f) l t) (e : assemble l = some a) :
    a.map (Form.eval s D f) = t := by
  induction h generalizing a with
  | nil => simp [assemble] at e; simp [← e]
  | cons h ht ih =>
    simp only [assemble,List.mapM_cons,id,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at e
    obtain ⟨b,hb,c,hc,rfl⟩ := e
    rw [List.map_cons,h b hb,ih hc]

theorem rows_ok {l : List Form} (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region)
    (e : assemble (table m r z) = some l) (f : Key → ℝ) :
    l.map (Form.eval (actual m r) Gate.bank f) = program m r z f :=
  assemble_ok (table_ok hm hr z f) e

end Erdos1020.Symbolic
end FileSymbolMatrix
