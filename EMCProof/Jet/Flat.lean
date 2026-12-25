module

public import EMCProof.Jet.Flatten

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
set_option maxRecDepth 64000
set_option maxHeartbeats 150000000
joinPages linear 0
joinPages markedLinear 1

theorem linear_eq : linear = computeCore0To602 := by
  funext a d u v p
  code_refl
theorem marked_eq : markedLinear = computeTag0To1891 := by
  funext a d u v p
  code_refl

end EMCProof.Jet
