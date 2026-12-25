module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Rebuild

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
collectJet computeTag681To1138 dataTag681To1138 3 681 457
theorem matchedTag681To1138 : Alphabet.matchesRows dataTag681To1138 (((Sparse.selected true).drop 681).take 457) := by
  unfold Alphabet.matchesRows
  code_refl
theorem computeTag681To1138_ok : Exact (fun a => (((markedPrices a).drop 681).take 457)) (((Sparse.selected true).drop 681).take 457) computeTag681To1138 := by
  refine Alphabet.exact dataTag681To1138 matchedTag681To1138 ?_
  intro a d u v p
  code_refl
end EMCProof.Jet
