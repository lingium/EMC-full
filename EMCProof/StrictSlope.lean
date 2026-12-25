module

public import EMCProof.ShortSlope
public import Vendor.Erdos1020General.Group04ChordWeights

@[expose] public section

/-!
The complement estimate for the short layer.
For at least three remaining rows its slope is strictly greater than the
one obtained from the link bound in ChordOutside. The two slopes agree
at zero for two remaining rows. See Vendor/README.md for the source of the
restriction maps and the two-level weights.
-/
open Finset EMC Erdos1020 Erdos1020.Twin Erdos1020.Slice
namespace EMCProof.Weighted
variable {n s k t d : ℕ} {G : Family n} {H : Row n → ℝ}

theorem star_strict (p : 0 < s) (a : s ≤ n) (b : d < n) :
    Twin.star (n+1) (s+1) (d+2) < (s+1)*n.choose (d+1) := by
  rw [star_step a,Nat.succ_mul]
  apply Nat.add_lt_add_right
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine lt_of_le_of_lt (star_union a) (Nat.mul_lt_mul_of_pos_left ?_ p)
  rw [Nat.choose_succ_succ']
  exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega : d ≤ m))

theorem strict_count (ht : 3 ≤ t) (hk : 2 ≤ k) :
    Twin.star (t*k) (t-1) k < (t*k-1).choose k := by
  rw [clique_size _ _ (by omega) (by omega)]
  let n := t*k-1
  have x : t ≤ t*k := Nat.le_mul_of_pos_right _ (by omega)
  have y : k ≤ t*k := Nat.le_mul_of_pos_left _ (by omega)
  have h := star_strict (n := n) (s := t-2) (d := k-2) (by omega)
    (by unfold n;omega) (by unfold n;omega)
  rw [show n+1 = t*k by unfold n;omega,show t-2+1=t-1 by omega,
    show k-2+1=k-1 by omega, Nat.sub_add_cancel hk] at h
  exact h

theorem avoid_cross (p : 0 < s) (b : d+1 ≤ n-s) :
    (n-s).choose (d+1) * n.choose d < (n-s).choose d * n.choose (d+1) := by
  apply Nat.lt_of_mul_lt_mul_right (a := d+1)
  rw [mul_right_comm _ (n.choose d),mul_assoc ((n-s).choose d),Nat.choose_succ_right_eq,
    Nat.choose_succ_right_eq]
  rw [mul_right_comm _ (n-s-d),← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (Nat.choose_pos (by omega))
    (Nat.choose_pos (by omega)))

theorem star_cross (p : 0 < s) (b : d+1 ≤ n-s) :
    Twin.star (n+1) s (d+1) * n.choose (d+1) <
      Twin.star n s (d+1) * (n+1).choose (d+1) := by
  have f := congrArg (fun z => z*n.choose (d+1)) (star_split (n+1) s (d+1))
  have g := congrArg (fun z => z*(n+1).choose (d+1)) (star_split n s (d+1))
  rw [show n+1-s=n-s+1 by omega, Nat.choose_succ_succ' (n-s) d,
    Nat.choose_succ_succ' n d] at f
  rw [Nat.choose_succ_succ' n d] at g
  rw [Nat.choose_succ_succ' n d]
  linarith only [f,g,avoid_cross p b]

noncomputable section
def coverage (n s d : ℕ) := (Twin.star n s d : ℝ)/n.choose d

theorem coverage_step (p : 0 < s) (h : 1 ≤ k) (b : k ≤ n-s) :
    coverage (n+1) s k < coverage n s k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have u : (0:ℝ) < n.choose (d+1) := by exact_mod_cast Nat.choose_pos (show d+1 ≤ n by omega)
  have v : (0:ℝ) < (n+1).choose (d+1) := by
    exact_mod_cast Nat.choose_pos (show d+1 ≤ n+1 by omega)
  unfold coverage
  rw [div_lt_div_iff₀ v u]
  exact_mod_cast star_cross p b

theorem cover_pos (p : 0 < s) (h : 1 ≤ k) (b : k ≤ n-s) : 0 < coverage n s k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have pos := Nat.choose_pos (show d ≤ n-s by omega)
  have less : (n-s).choose (d+1) < n.choose (d+1) := by
    have high := Nat.choose_le_choose (d+1) (show n-s+1 ≤ n by omega)
    rw [Nat.choose_succ_succ'] at high
    exact (Nat.lt_add_of_pos_left pos).trans_le high
  exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt less)
    (by exact_mod_cast Nat.choose_pos (show d+1 ≤ n by omega))

def gap (t k : ℕ) :=
  (((t*k-1).choose k - Twin.star (t*k) (t-1) k : ℕ):ℝ)/(t*k).choose k
def slope (t k : ℕ) := gap t k / coverage (t*k) (t-1) (k-1)

theorem slope_nonneg (t k : ℕ) : 0 ≤ slope t k := by
  unfold slope gap coverage
  positivity

theorem room (ht : 2 ≤ t) (hk : 2 ≤ k) : k ≤ t*k-1-(t-1) :=
  ChordCut.room ht hk rfl

theorem stronger (ht : 3 ≤ t) (hk : 2 ≤ k) :
    gap t k / target t k < slope t k := by
  have a := room (by omega : 2 ≤ t) hk
  have u : t*k-1+1 = t*k := Nat.sub_add_cancel (by omega)
  have pos : 0 < gap t k := div_pos
    (by exact_mod_cast Nat.sub_pos_of_lt (strict_count ht hk))
    (by exact_mod_cast Nat.choose_pos (show k ≤ t*k by omega))
  have v := coverage_step (s := t-1) (k := k-1) (n := t*k-1) (by omega) (by omega) (by omega)
  rw [u] at v
  exact div_lt_div_of_pos_left pos (cover_pos (by omega) (by omega) (by omega)) v

theorem gains (ht : 2 ≤ t) (hk : 2 ≤ k) :
    (t*k-1).choose k - Twin.star (t*k) (t-1) k +
      Twin.star (t*k-1) (t-1) (k-1) = ((t*k-1)-(t-1)).choose k := by
  have p := short_nonnegative ht hk
  have j := room ht hk
  have e := pascal (show t-1 ≤ t*k-1 by omega) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ t*k by omega),Nat.sub_add_cancel (show 1 ≤ k by omega)] at e
  have f := star_split (t*k-1) (t-1) k
  omega

theorem gap_eq (ht : 2 ≤ t) (hk : 2 ≤ k) :
    gap t k = (1-1/(t:ℝ))*failure t k - 1/(t:ℝ)*target t k := by
  have pos := room ht hk
  have v : (0:ℝ) < (t*k-1).choose (k-1) := by
    exact_mod_cast Nat.choose_pos (show k-1 ≤ t*k-1 by omega)
  have y := congrArg (fun v : ℕ => (v:ℝ)) (gains ht hk)
  rw [Nat.cast_add] at y
  have a : (0:ℝ) < (t:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < t by omega))
  have b : 0 < (t:ℝ) := by positivity
  have g : failure t k = (((t*k-1)-(t-1)).choose k : ℝ) /
      (((t:ℝ)-1) * (t*k-1).choose (k-1)) := by
    rw [Slice.failure,clique_size t k (by omega) (by omega),Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ t by omega),Nat.cast_one]
  rw [gap,target,g,Nat.choose_mul_right (m := t) (by omega : k ≠ 0),Nat.cast_mul,← y]
  field_simp
  ring

theorem link_coefficient (ht : 2 ≤ t) (hk : 2 ≤ k) :
    gap t k / target t k = (lowWeight t k-1/(t:ℝ))/upWeight t k := by
  have size := room ht hk
  have a : 0 < target t k := cover_pos (n := t*k-1) (s := t-1) (k := k-1) (by omega) (by omega) (by omega)
  have b := failure_pos ht hk
  have p : 0 < (t:ℝ) := by positivity
  rw [gap_eq ht hk,up_eq ht hk,lowWeight]
  field_simp
  ring

theorem strict_slope (ht : 3 ≤ t) (hk : 2 ≤ k) :
    (lowWeight t k-1/(t:ℝ))/upWeight t k < slope t k := by
  rw [← link_coefficient (by omega) hk]
  exact stronger ht hk

theorem two_slope (hk : 2 ≤ k) : slope 2 k = 0 := by
  have g : Twin.star (2*k) 1 k = (2*k-1).choose k := by
    have e : 2*k-1+1=2*k := Nat.sub_add_cancel (by omega)
    have h := star_step (d := k-1) (n := 2*k-1) (s := 0) (by omega)
    rw [e,Nat.sub_add_cancel (by omega : 1 ≤ k),show Twin.star (2*k-1) 0 k=0 by simp [Twin.star]] at h
    simpa [clique_size 2 k (by decide) (by omega)] using h
  unfold slope gap
  rw [show 2-1 = (1:ℕ) by decide,g,Nat.sub_self]
  simp
end
end EMCProof.Weighted
