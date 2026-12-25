module

public import EMCProof.Trace

@[expose] public section

/-! The strengthened complementary inequality at one point beyond the two-layer chord. -/
open Finset Erdos1020 Erdos1020.Twin
namespace EMCProof.Weighted
variable {n s k t d : ℕ} {G H : Family n}

theorem star_step (_h : s ≤ n) :
    star (n+1) (s+1) (d+1) = star n s (d+1) + n.choose d := by
  have a := star_split n s (d+1)
  have b := star_split (n+1) (s+1) (d+1)
  rw [Nat.succ_sub_succ_eq_sub,Nat.choose_succ_succ'] at b
  omega

theorem star_union (h : s ≤ n+1) : star (n+1) s (d+1) ≤ s*n.choose d := by
  induction s generalizing n with
  | zero => simp [Twin.star]
  | succ s ih =>
    rw [star_step (by omega),Nat.succ_mul]
    apply Nat.add_le_add_right
    cases n with
    | zero => simp [Twin.star]
    | succ n =>
      exact (ih (by omega)).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose d (by omega)))

theorem clique_size (t k : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    (t*k-1).choose k = (t-1)*(t*k-1).choose (k-1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let n := (u+1)*(d+1)-1
  have e : (u+1)*(d+1) = n+1 := by
    have : 1 ≤ (u+1)*(d+1) := Nat.mul_pos (by omega) (by omega)
    unfold n;omega
  change n.choose (d+1) = u*n.choose d
  have c := Nat.add_one_mul_choose_eq n d
  rw [Nat.choose_succ_succ'] at c
  rw [← e] at c
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d)
  linarith only [c]

theorem short_nonnegative (ht : 2 ≤ t) (hk : 2 ≤ k) :
    star (t*k) (t-1) k ≤ (t*k-1).choose k := by
  have a : t ≤ t*k := Nat.le_mul_of_pos_right _ (by omega)
  rw [clique_size _ _ (by omega) (by omega)]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change t ≤ t*(d+1) at a
  have u := star_union (n := t*(d+1)-1) (s := t-1) (d := d) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ t*(d+1) by omega)] at u
  exact u

theorem scaled {c p U V C g h : ℕ} (pos : 0 < c+p)
    (long : (c+p)*g ≤ c*C+p*U) (short : (c+p)*h ≤ p*V) (order : U ≤ C) :
    g*V+(C-U)*h ≤ C*V := by
  have i := Nat.mul_le_mul_right V long
  have j := Nat.mul_le_mul_left (C-U) short
  have e := congrArg (fun x => p*V*x) (Nat.sub_add_cancel order)
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [i,j,e]

theorem short_slope {A D : Family (t*k)}
    (ht : 2 ≤ t) (hk : 2 ≤ k) (ls : LSStatement t k)
    (ug : ∀ X ∈ A, X.card = k) (uh : ∀ X ∈ D, X.card = k-1)
    (ins : Completes A D) (free : ¬ A.HasHypergraphMatching t) :
    A.card * star (t*k) (t-1) (k-1) +
      ((t*k-1).choose k - star (t*k) (t-1) k)*D.card ≤
      (t*k-1).choose k * star (t*k) (t-1) (k-1) := by
  obtain ⟨c,p,o,i,j⟩ := support ht hk le_rfl ls ug uh ins free
  exact scaled o i j (short_nonnegative ht hk)

theorem weighted (ht : 2 ≤ t) (hk : 2 ≤ k) (hn : t*k-1 ≤ n)
    (ls : LSStatement t k) (ug : ∀ X ∈ G, X.card = k) (uh : ∀ X ∈ H, X.card = k-1)
    (free : ¬ (G ∪ H).HasHypergraphMatching t) (u v : ℕ) :
    u*G.card+v*H.card ≤ max (u*(t*k-1).choose k)
      (u*star n (t-1) k + v*star n (t-1) (k-1)) := by
  obtain ⟨c,p,o,i,j⟩ := interpolation ht hk hn ls ug uh free
  apply Nat.le_of_mul_le_mul_left _ o
  have a := Nat.mul_le_mul_left c (le_max_left (u*(t*k-1).choose k)
    (u*star n (t-1) k + v*star n (t-1) (k-1)))
  have b := Nat.mul_le_mul_left p (le_max_right (u*(t*k-1).choose k)
    (u*star n (t-1) k + v*star n (t-1) (k-1)))
  linarith only [Nat.mul_le_mul_left u i,Nat.mul_le_mul_left v j,a,b]

end EMCProof.Weighted
