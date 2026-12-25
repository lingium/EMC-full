module

public import EMCProof.Clear
public import EMCProof.PencilBridge

@[expose] public section

/-! Any lower rectangle of verified exclusions yields all ground-set sizes in that rectangle. -/
open Finset EMC Erdos1020 Erdos1020.Slice Erdos1020.Slice.Traces.Moments
namespace EMCProof.Fast
theorem Clear.step {s k : ℕ} (closed : Clear s k) (hs : 2 ≤ s) (hk : 3 ≤ k)
    (prev : Previous s k) : LSStatement (s+1) k := by
  have a : Slice.Excludes (s+1) k := by
    intro G H o
    obtain ⟨z,ne,f,h⟩ := (candidate hs hk rfl prev o).word_bound
    exact closed.ruled z ne f h
  exact ((Slice.excludes_iff (by omega) (by omega)).mp a).chord (by omega) (by omega)

end EMCProof.Fast

namespace EMCProof
open Fast
variable {s k n : ℕ} {G : Family n}

/-- Only the interior needs a certificate. The corner (2,3) is settled by counting. -/
def Rectangle (s k : ℕ) := ∀ m ≤ s, ∀ r ≤ k, Required m r → Clear m r

theorem Rectangle.layers (e : Rectangle s k) {t : ℕ} (ht : 2 ≤ t) (top : t ≤ s+1) :
    ∀ r, 2 ≤ r → r ≤ k → LSStatement t r := by
  induction t, ht using Nat.le_induction with
  | base => exact fun r hr _ => LS3Hall.ls_two r (by omega)
  | succ m hm prev =>
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => ls_graph (m+1) (by omega)
    | succ r hr ih =>
      intro hi
      by_cases exc : m = 2 ∧ r = 2
      · obtain ⟨rfl,rfl⟩ := exc
        exact Eight.ls33
      have p : Previous m (r+1) :=
        ⟨prev (by omega) _ (by omega) hi,ih (by omega),prev (by omega) _ hr (by omega)⟩
      exact (e m (by omega) (r+1) hi ⟨hm,by omega,by omega⟩).step hm (by omega) p

theorem Rectangle.emc (e : Rectangle s k) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    EMCStatement k (s+1) := by
  rcases hk.eq_or_lt with rfl | h
  · exact singleRank hs
  exact twinEndBridge (by omega) (by omega) (e.layers (by omega) le_rfl k (by omega) le_rfl)

theorem Rectangle.family (e : Rectangle s k) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hn : (s+1)*k ≤ n) (uniform : ∀ X ∈ G, X.card = k)
    (free : ¬ G.HasHypergraphMatching (s+1)) :
    G.card ≤ max (((s+1)*k-1).choose k) (n.choose k - (n-s).choose k) := by
  have le : G.card ≤ f n k (s+1) := by
    let : DecidablePred (fun U : Family n => ¬ U.HasHypergraphMatching (s+1)) :=
      fun _ => Classical.propDecidable _
    unfold f Hypergraph.extremalNumber
    apply le_sup
    rw [mem_filter,mem_powerset]
    exact ⟨fun _ h => Twin.in_layer.mpr (uniform _ h),free⟩
  have nm : s+1 ≤ n := (Nat.le_mul_of_pos_right _ hk).trans hn
  rw [e.emc hk hs n (by rw [Nat.mul_comm];omega),emcBound,Nat.mul_comm k,
    show n-(s+1)+1=n-s by omega] at le
  exact le
end EMCProof
