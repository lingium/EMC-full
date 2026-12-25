module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Rebuild

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
collectJet computeCore186To255 dataCore186To255 0 186 69
theorem computeCore186To255_compiled : Alphabet.Compiled (fun a => (((basicPrices a).drop 186).take 69)) dataCore186To255 computeCore186To255 := by
  intro a d u v p
  code_refl
end EMCProof.Jet
