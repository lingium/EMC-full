module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Tag0To96
public import EMCProof.Jet.Tag96To447

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
noncomputable def dataTag0To447 : Alphabet.Table := dataTag0To96 ++ dataTag96To447
noncomputable def computeTag0To447 := together computeTag0To96 computeTag96To447
theorem matchedTag0To447 : Alphabet.matchesRows dataTag0To447 ((Sparse.selected true).take 447) := by
  refine Alphabet.concat matchedTag0To96 matchedTag96To447 ?_
  code_refl
theorem computeTag0To447_ok : Exact (fun a => ((markedPrices a).take 447)) ((Sparse.selected true).take 447) computeTag0To447 := by
  refine glue computeTag0To96_ok computeTag96To447_ok ?_ ?_ ?_
  · intro a;code_refl
  · code_refl
  intro a;code_refl
end EMCProof.Jet
