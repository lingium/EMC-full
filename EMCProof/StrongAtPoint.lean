module

public import EMCProof.StrictSlope

@[expose] public section

/-! Deduce the weaker mixed inequality used by the moment matrices from the weighted
two-layer estimate. This proof is uniform over all remaining matching sizes. -/
open Finset EMC Erdos1020 Erdos1020.Twin Erdos1020.Slice
namespace EMCProof.Weighted
variable {n s k : ℕ}
theorem lo_clique (hs : 2 ≤ s) (hk : 2 ≤ k) :
    ((s*k-1).choose k : ℝ)/(s*k).choose k = 1 - 1/(s:ℝ) := by
  have a := room hs hk
  have t : (0:ℝ) < (s*k-1).choose (k-1) := by
    exact_mod_cast Nat.choose_pos (show k-1 ≤ s*k-1 by omega)
  have u : 0 < (s:ℝ) := by positivity
  rw [clique_size _ _ (by omega) (by omega), Nat.choose_mul_right (m := s) (by omega : k ≠ 0),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show 1 ≤ s by omega),Nat.cast_one]
  field_simp

theorem normalized {A D : Family (s*k)} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (ls : LSStatement s k)
    (ua : ∀ X ∈ A, X.card = k) (ud : ∀ X ∈ D, X.card = k-1)
    (ins : Completes A D) (free : ¬ A.HasHypergraphMatching s) :
    density k A + slope s k * density (k-1) D ≤ 1-1/(s:ℝ) := by
  have a := room hs hk
  have p : (0:ℝ) < (s*k).choose k := by
    exact_mod_cast Nat.choose_pos (show k ≤ s*k by omega)
  have q : (0:ℝ) < (s*k).choose (k-1) := by
    exact_mod_cast Nat.choose_pos (show k-1 ≤ s*k by omega)
  have r := cover_pos (n := s*k) (s := s-1) (k := k-1) (by omega) (by omega) (by omega)
  have e : (0:ℝ) < Twin.star (s*k) (s-1) (k-1) :=
    (div_pos_iff_of_pos_right q).mp r
  have h : (A.card:ℝ)*Twin.star (s*k) (s-1) (k-1) +
      (((s*k-1).choose k - Twin.star (s*k) (s-1) k:ℕ):ℝ)*D.card ≤
        ((s*k-1).choose k : ℝ) * Twin.star (s*k) (s-1) (k-1) := by
    exact_mod_cast short_slope hs hk ls ua ud ins free
  rw [← lo_clique hs hk,slope,gap,coverage,density,density]
  field_simp
  linarith only [h]

theorem recovers (hs : 2 ≤ s) (hk : 2 ≤ k) {g h : ℝ} (nn : 0 ≤ h)
    (strong : g + slope s k*h ≤ 1-1/(s:ℝ)) :
    Score s k g h ≤ upWeight s k - 1/(s:ℝ)*(upWeight s k-h) := by
  have a : (lowWeight s k-1/(s:ℝ))/upWeight s k ≤ slope s k := by
    rcases hs.eq_or_lt with rfl|l
    · rw [← link_coefficient (by decide) hk,two_slope hk]
      have z := two_slope hk
      have v : 0 < coverage (2*k) (2-1) (k-1) := by
        apply cover_pos <;> omega
      rw [slope,div_eq_zero_iff] at z
      rw [z.resolve_right v.ne',zero_div]
    exact (strict_slope l hk).le
  have i := mul_le_mul_of_nonneg_right a nn
  have size := room hs hk
  have p : 0 < upWeight s k := by
    rw [up_eq hs hk]
    have a : 0 < target s k :=
      cover_pos (n := s*k-1) (s := s-1) (k := k-1) (by omega) (by omega) (by omega)
    exact div_pos a (add_pos a (failure_pos hs hk))
  have q := mul_le_mul_of_nonneg_left ((add_le_add le_rfl i).trans strong) p.le
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ p.ne'] at q
  unfold Score
  linarith only [q]

theorem as_score {q : ℕ} {A D : Family (q+1)} {w : ℝ}
    (hs : 2 ≤ s) (hk : 2 ≤ k) (size : q = s*k-1) (ls : LSStatement s k)
    (ua : ∀ X ∈ A, X.card = k) (ud : ∀ X ∈ D, X.card = k-1)
    (ins : Completes A D) (free : ¬ A.HasHypergraphMatching s)
    (le : w ≤ density (k-1) D) :
    Score s k (density k A) w ≤ upWeight s k - 1/(s:ℝ)*(upWeight s k-w) := by
  have a : q+1 = s*k := by
    have : 1 ≤ s*k := Nat.mul_pos (by omega) (by omega)
    omega
  suffices all : ∀ m : ℕ, m = s*k → ∀ G H : Family m, (∀ X ∈ G, X.card = k) →
      (∀ X ∈ H, X.card = k-1) → Completes G H → ¬ G.HasHypergraphMatching s →
      w ≤ density (k-1) H → Score s k (density k G) w ≤
          upWeight s k - 1/(s:ℝ)*(upWeight s k-w) from all _ a A D ua ud ins free le
  intro m eq G H ug uh e f a
  subst m
  by_cases u : 0 ≤ w
  · exact recovers hs hk u ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left a (slope_nonneg s k))).trans (normalized hs hk ls ug uh e f))
  have hn : 0 ≤ density (k-1) H := by unfold density; positivity
  have old := recovers hs hk hn (normalized hs hk ls ug uh e f)
  have margin : (1:ℝ)/s ≤ lowWeight s k := by
    have h : 0 ≤ gap s k / target s k := div_nonneg (by unfold gap; positivity) (target_nonneg s k)
    rw [link_coefficient hs hk] at h
    have b : 0 < upWeight s k := by
      rw [up_eq hs hk]
      have sz := room hs hk
      have p : 0 < target s k :=
        cover_pos (n := s*k-1) (s := s-1) (k := k-1) (by omega) (by omega) (by omega)
      exact div_pos p (add_pos p (failure_pos hs hk))
    have rel := (le_div_iff₀ b).mp h
    rw [zero_mul] at rel
    exact sub_nonneg.mp rel
  unfold Score at old ⊢
  linarith only [old,mul_nonneg (sub_nonneg.mpr margin) (sub_nonneg.mpr a)]

end EMCProof.Weighted
