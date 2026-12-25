module

public import EMCProof.Point

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Symbolic
open Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code

namespace EMCProof
namespace Fast
open Sparse

theorem receipts_at {s k p q : ℕ} (z : Region)
    (a : s+1 ≤ 4 ↔ p+1 ≤ 4) (b : 25 ≤ s+1 ∧ 24 ≤ k ↔ 25 ≤ p+1 ∧ 24 ≤ q) :
    receipts s k z = receipts p q z := by
  cases z <;> simp only [receipts,products,Symbolic.sequence,fees,propext a,propext b]

end Fast
end EMCProof
