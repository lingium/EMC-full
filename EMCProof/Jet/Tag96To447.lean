module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Tag96To189
public import EMCProof.Jet.Tag189To447

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
noncomputable def dataTag96To447 : Alphabet.Table := dataTag96To189 ++ dataTag189To447
noncomputable def computeTag96To447 := together computeTag96To189 computeTag189To447
theorem matchedTag96To447 : Alphabet.matchesRows dataTag96To447 (((Sparse.selected true).drop 96).take 351) := by
  refine Alphabet.concat matchedTag96To189 matchedTag189To447 ?_
  code_refl
theorem computeTag96To447_ok : Exact (fun a => (((markedPrices a).drop 96).take 351)) (((Sparse.selected true).drop 96).take 351) computeTag96To447 := by
  refine glue computeTag96To189_ok computeTag189To447_ok ?_ ?_ ?_
  · intro a;code_refl
  · code_refl
  intro a;code_refl
end EMCProof.Jet
