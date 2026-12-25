module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Rebuild

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
collectJet computeTag0To96 dataTag0To96 3 0 96
theorem matchedTag0To96 : Alphabet.matchesRows dataTag0To96 ((Sparse.selected true).take 96) := by
  unfold Alphabet.matchesRows
  code_refl
theorem computeTag0To96_ok : Exact (fun a => ((markedPrices a).take 96)) ((Sparse.selected true).take 96) computeTag0To96 := by
  refine Alphabet.exact dataTag0To96 matchedTag0To96 ?_
  intro a d u v p
  code_refl
end EMCProof.Jet
