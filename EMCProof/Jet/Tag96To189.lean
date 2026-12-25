module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Rebuild

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
collectJet computeTag96To189 dataTag96To189 3 96 93
theorem matchedTag96To189 : Alphabet.matchesRows dataTag96To189 (((Sparse.selected true).drop 96).take 93) := by
  unfold Alphabet.matchesRows
  code_refl
theorem computeTag96To189_ok : Exact (fun a => (((markedPrices a).drop 96).take 93)) (((Sparse.selected true).drop 96).take 93) computeTag96To189 := by
  refine Alphabet.exact dataTag96To189 matchedTag96To189 ?_
  intro a d u v p
  code_refl
end EMCProof.Jet
