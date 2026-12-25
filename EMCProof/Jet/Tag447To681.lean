module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Rebuild

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
collectJet computeTag447To681 dataTag447To681 3 447 234
theorem matchedTag447To681 : Alphabet.matchesRows dataTag447To681 (((Sparse.selected true).drop 447).take 234) := by
  unfold Alphabet.matchesRows
  code_refl
theorem computeTag447To681_ok : Exact (fun a => (((markedPrices a).drop 447).take 234)) (((Sparse.selected true).drop 447).take 234) computeTag447To681 := by
  refine Alphabet.exact dataTag447To681 matchedTag447To681 ?_
  intro a d u v p
  code_refl
end EMCProof.Jet
