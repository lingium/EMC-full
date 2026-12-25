module

public import EMCProof.Layout

@[expose] public section

namespace EMCProof.Fast
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
makePlan refs
theorem short0 : verify (original refs false false) 6 (sizes false false) = true := by decide +kernel
theorem short1 : verify (original refs false true) 6 (sizes false true) = true := by decide +kernel
theorem wide0 : verify (original refs true false) 6 (sizes true false) = true := by decide +kernel
theorem wide1 : verify (original refs true true) 6 (sizes true true) = true := by decide +kernel

theorem consistent : Consistent refs := by
  intro a b
  cases a <;> cases b
  · exact short0
  · exact short1
  · exact wide0
  · exact wide1
end EMCProof.Fast
