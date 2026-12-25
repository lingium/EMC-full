module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Core0To58
public import EMCProof.Jet.Core58To186

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
noncomputable def dataCore0To186 : Alphabet.Table := dataCore0To58 ++ dataCore58To186
noncomputable def computeCore0To186 := together computeCore0To58 computeCore58To186
theorem computeCore0To186_compiled : Alphabet.Compiled (fun a => ((basicPrices a).take 186)) dataCore0To186 computeCore0To186 := by
  refine Alphabet.chain computeCore0To58_compiled computeCore58To186_compiled ?_ ?_
  · intro a; code_refl
  intro a; code_refl
end EMCProof.Jet
