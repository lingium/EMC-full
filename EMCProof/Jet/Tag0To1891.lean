module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Tag0To447
public import EMCProof.Jet.Tag447To1891

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
noncomputable def dataTag0To1891 : Alphabet.Table := dataTag0To447 ++ dataTag447To1891
noncomputable def computeTag0To1891 := together computeTag0To447 computeTag447To1891
theorem matchedTag0To1891 : Alphabet.matchesRows dataTag0To1891 (Sparse.selected true) := by
  refine Alphabet.concat matchedTag0To447 matchedTag447To1891 ?_
  code_refl
theorem computeTag0To1891_ok : Exact (fun a => (markedPrices a)) (Sparse.selected true) computeTag0To1891 := by
  refine glue computeTag0To447_ok computeTag447To1891_ok ?_ ?_ ?_
  · intro a;code_refl
  · code_refl
  intro a;code_refl
end EMCProof.Jet
