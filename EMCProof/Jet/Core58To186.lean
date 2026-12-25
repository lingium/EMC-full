module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Rebuild

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
collectJet computeCore58To186 dataCore58To186 0 58 128
theorem computeCore58To186_compiled : Alphabet.Compiled (fun a => (((basicPrices a).drop 58).take 128)) dataCore58To186 computeCore58To186 := by
  intro a d u v p
  code_refl
end EMCProof.Jet
