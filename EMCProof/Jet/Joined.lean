module

public import EMCProof.Jet.Link
public import EMCProof.Jet.Core0To602
public import EMCProof.Jet.Tag0To1891

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000
theorem computeCore0To602_ok :
    Exact basicPrices (Sparse.selected false) computeCore0To602 := by
  refine Alphabet.exact dataCore0To602 (Alphabet.derive matchedTag0To1891 ?_) computeCore0To602_compiled
  code_refl
end EMCProof.Jet
