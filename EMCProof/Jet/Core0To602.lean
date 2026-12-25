module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Core0To186
public import EMCProof.Jet.Core186To602

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
noncomputable def dataCore0To602 : Alphabet.Table := dataCore0To186 ++ dataCore186To602
noncomputable def computeCore0To602 := together computeCore0To186 computeCore186To602
theorem computeCore0To602_compiled : Alphabet.Compiled (fun a => (basicPrices a)) dataCore0To602 computeCore0To602 := by
  refine Alphabet.chain computeCore0To186_compiled computeCore186To602_compiled ?_ ?_
  · intro a; code_refl
  intro a; code_refl
end EMCProof.Jet
