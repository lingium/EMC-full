module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Core186To255
public import EMCProof.Jet.Core255To602

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
noncomputable def dataCore186To602 : Alphabet.Table := dataCore186To255 ++ dataCore255To602
noncomputable def computeCore186To602 := together computeCore186To255 computeCore255To602
theorem computeCore186To602_compiled : Alphabet.Compiled (fun a => ((basicPrices a).drop 186)) dataCore186To602 computeCore186To602 := by
  refine Alphabet.chain computeCore186To255_compiled computeCore255To602_compiled ?_ ?_
  · intro a; code_refl
  intro a; code_refl
end EMCProof.Jet
