module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Tag447To681
public import EMCProof.Jet.Tag681To1891

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
noncomputable def dataTag447To1891 : Alphabet.Table := dataTag447To681 ++ dataTag681To1891
noncomputable def computeTag447To1891 := together computeTag447To681 computeTag681To1891
theorem matchedTag447To1891 : Alphabet.matchesRows dataTag447To1891 ((Sparse.selected true).drop 447) := by
  refine Alphabet.concat matchedTag447To681 matchedTag681To1891 ?_
  code_refl
theorem computeTag447To1891_ok : Exact (fun a => ((markedPrices a).drop 447)) ((Sparse.selected true).drop 447) computeTag447To1891 := by
  refine glue computeTag447To681_ok computeTag681To1891_ok ?_ ?_ ?_
  · intro a;code_refl
  · code_refl
  intro a;code_refl
end EMCProof.Jet
