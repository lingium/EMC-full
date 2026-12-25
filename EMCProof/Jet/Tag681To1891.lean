module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Tag681To1138
public import EMCProof.Jet.Tag1138To1891

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
noncomputable def dataTag681To1891 : Alphabet.Table := dataTag681To1138 ++ dataTag1138To1891
noncomputable def computeTag681To1891 := together computeTag681To1138 computeTag1138To1891
theorem matchedTag681To1891 : Alphabet.matchesRows dataTag681To1891 ((Sparse.selected true).drop 681) := by
  refine Alphabet.concat matchedTag681To1138 matchedTag1138To1891 ?_
  code_refl
theorem computeTag681To1891_ok : Exact (fun a => ((markedPrices a).drop 681)) ((Sparse.selected true).drop 681) computeTag681To1891 := by
  refine glue computeTag681To1138_ok computeTag1138To1891_ok ?_ ?_ ?_
  · intro a;code_refl
  · code_refl
  intro a;code_refl
end EMCProof.Jet
