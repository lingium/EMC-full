module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Rebuild

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
collectJet computeTag1138To1891 dataTag1138To1891 3 1138 753
theorem matchedTag1138To1891 : Alphabet.matchesRows dataTag1138To1891 ((Sparse.selected true).drop 1138) := by
  unfold Alphabet.matchesRows
  code_refl
theorem computeTag1138To1891_ok : Exact (fun a => ((markedPrices a).drop 1138)) ((Sparse.selected true).drop 1138) computeTag1138To1891 := by
  refine Alphabet.exact dataTag1138To1891 matchedTag1138To1891 ?_
  intro a d u v p
  code_refl
end EMCProof.Jet
