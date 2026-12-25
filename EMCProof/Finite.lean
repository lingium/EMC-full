module

public import EMCProof.Layers
public import EMCProof.Range.ShortRanks
public import EMCProof.Range.Interior

@[expose] public section

open Erdos1020
namespace EMCProof
theorem centre {s k : ℕ} (h : Required s k) (hs : s ≤ 23) (hk : k ≤ 23) :
    Fast.Clear s k := by
  rcases Nat.lt_or_ge k 9 with i | i
  · obtain ⟨p,q,e⟩ := h
    rcases Nat.lt_or_ge s 4 with small | large
    · interval_cases s
      · exact Jet.Cover.D2 _ _ (Jet.Band.here 2)
          ⟨show 4 ≤ k by omega,Or.inr (show k ≤ 8 by omega)⟩
      · exact Jet.Cover.D3 _ _ (Jet.Band.here 3) ⟨q,Or.inr (show k ≤ 8 by omega)⟩
    exact Jet.Cover.allS k q (by omega) _ _ ⟨large,Or.inr hs⟩ (Jet.Band.here k)
  exact Jet.Cover.allI s h.1 hs _ _ (Jet.Band.here s) ⟨i,Or.inr hk⟩

theorem central {s k : ℕ} (hs : s ≤ 23) (hk : k ≤ 23) : Rectangle s k :=
  fun _ m _ r h => centre h (m.trans hs) (r.trans hk)

theorem finiteEMC {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (a : s ≤ 23) (b : k ≤ 23) :
    EMCStatement k (s+1) := (central a b).emc hk hs
end EMCProof
