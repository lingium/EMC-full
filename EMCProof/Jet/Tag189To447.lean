module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Rebuild

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
collectJet computeTag189To447 dataTag189To447 3 189 258
theorem matchedTag189To447 : Alphabet.matchesRows dataTag189To447 (((Sparse.selected true).drop 189).take 258) := by
  unfold Alphabet.matchesRows
  code_refl
theorem computeTag189To447_ok : Exact (fun a => (((markedPrices a).drop 189).take 258)) (((Sparse.selected true).drop 189).take 258) computeTag189To447 := by
  refine Alphabet.exact dataTag189To447 matchedTag189To447 ?_
  intro a d u v p
  code_refl
end EMCProof.Jet
