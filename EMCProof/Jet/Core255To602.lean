module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Rebuild

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
collectJet computeCore255To602 dataCore255To602 0 255 347
theorem computeCore255To602_compiled : Alphabet.Compiled (fun a => ((basicPrices a).drop 255)) dataCore255To602 computeCore255To602 := by
  intro a d u v p
  code_refl
end EMCProof.Jet
