module

public import Vendor.Erdos1020General.Group02SliceStars
public import Vendor.Erdos1020General.Group03ChordProjection
public import Vendor.EMC.MomentsCompare

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/ChordWeights.lean -/
section FileChordWeights
/-! Hypotheses on fractional admissible pairs. These apply both to a
trimmed violation of LS and to an ordinary pair on its equality line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

abbrev Row (n : ℕ) := Finset (Fin n)

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {a b t : ℝ}

def Decreasing (H : Row n → ℝ) : Prop :=
  ∀ (X : Row n) (i j : Fin n), i < j → j ∈ X → i ∉ X → H X ≤ H (insert i (X.erase j))

structure Pair (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop where
  shifted : IsLeftShifted G
  uniform : ∀ X ∈ G, X.card = r
  dec : Decreasing H
  range : ∀ Y, 0 ≤ H Y ∧ H Y ≤ 1
  support : ∀ Y, 0 < H Y → Y ∈ Twin.eligible k r G

def blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) (X : Row n) :=
  a * ind G X + b * nested (r-1) H X

def price (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b t : ℝ) (i : Fin n) :=
  coeff r (blend r G H a b) i / t

theorem decreasing_ind (sh : IsLeftShifted G) : Decreasing (ind G) := by
  intro X i j hij hj hi
  by_cases hx : X ∈ G
  · simp [ind, hx, sh i j hij X hx hj hi]
  simp [ind,hx]
  split <;> norm_num

theorem Pair.actual {L : Family n} (sh : IsLeftShifted G) (u : ∀ X ∈ G, X.card = r)
    (sl : IsLeftShifted L) (sub : L ⊆ Twin.eligible k r G) : Pair k r G (ind L) := by
  refine ⟨sh,u,decreasing_ind sl,?_,?_⟩
  · intro Y
    unfold ind
    split <;> norm_num
  intro Y hy
  by_contra bad
  have v : Y ∉ L := fun e => bad (sub e)
  simp [ind,v] at hy

theorem Pair.cut (c : ChordCut k r n) : Pair k r c.G (fun Y => (c.weight Y : ℝ)) := by
  have b (Y) : 0 ≤ c.weight Y ∧ c.weight Y ≤ 1 := by
    unfold ChordCut.weight
    split_ifs
    · norm_num
    · exact ⟨c.theta_bounds.1,c.theta_bounds.2.le⟩
    · norm_num
  refine ⟨c.upper,c.uniform,?_,fun Y => by exact_mod_cast b Y,?_⟩
  · intro X i j lt hj hi
    have h : c.weight X ≤ c.weight (insert i (X.erase j)) := by
      by_cases good : 0 < c.weight X
      · rw [c.strict_predecessor good lt hj hi]; exact (b X).2
      exact le_trans (le_of_not_gt good) (b _).1
    dsimp only
    exact_mod_cast h
  intro Y hy
  exact c.sub (c.supported (by exact_mod_cast hy))

theorem Decreasing.compare (h : Decreasing H) {i j : Fin n} {Y : Row n}
    (lt : i < j) (hi : i ∉ Y) (hj : j ∉ Y) : H (insert j Y) ≤ H (insert i Y) := by
  simpa only [erase_insert hj] using
    h (insert j Y) i j lt (mem_insert_self _ _) (by simp [lt.ne,hi])

theorem Decreasing.mono (h : Decreasing H) (r : ℕ) : ShiftMono r H := by
  intro i j lt X hx
  have e := (mem_powersetCard.mp hx).1
  apply h.compare lt
  · exact fun hi => (mem_sdiff.mp (e hi)).2 (by simp)
  exact fun hj => (mem_sdiff.mp (e hj)).2 (by simp)

theorem Decreasing.lift (h : Decreasing H) (hr : 2 ≤ r) :
    ShiftMono r (nested (r-1) H) := by
  intro i j lt X hx
  have e := (mem_powersetCard.mp hx).1
  have hi : i ∉ X := fun m => (mem_sdiff.mp (e m)).2 (by simp)
  have hj : j ∉ X := fun m => (mem_sdiff.mp (e m)).2 (by simp)
  have ht : 1 ≤ r-1 := by omega
  unfold nested
  rw [avg_insert X j hj _ ht, avg_insert X i hi _ ht]
  apply add_le_add_left
  refine mul_le_mul_of_nonneg_left (avg_mono ?_) (by positivity)
  intro Y hY
  have sub := (mem_powersetCard.mp hY).1
  exact h.compare lt (fun m => hi (sub m)) (fun m => hj (sub m))

theorem Pair.ordered (h : Pair k r G H) (hr : 2 ≤ r) (hn : r < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : Antitone (price r G H a b t) := by
  have mono : ShiftMono r (blend r G H a b) := by
    intro i j lt X hx
    exact add_le_add (mul_le_mul_of_nonneg_left ((decreasing_ind h.shifted).mono r i j lt X hx) ha)
      (mul_le_mul_of_nonneg_left (h.dec.lift hr i j lt X hx) hb)
  have hp := coeff_antitone (by omega : 0 < r) (by rwa [Fintype.card_fin]) mono
  exact fun _ _ hij => div_le_div_of_nonneg_right (hp hij) ht

theorem price_sum (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b t : ℝ) :
    ∑ i, price r G H a b t i = 0 := by
  simp only [price, ← sum_div, sum_coeff, zero_div]

theorem Pair.cross (h : Pair k r G H) (hr : 2 ≤ r) (hn : r < n) :
    0 ≤ linearGram r (ind G) (nested (r-1) H) := by
  have pos : 0 < r := by omega
  have size : r < Fintype.card (Fin n) := by simpa
  have g := coeff_antitone pos size ((decreasing_ind h.shifted).mono r)
  have l := coeff_antitone pos size (h.dec.lift hr)
  have prod := (g.monovary l).sum_mul_sum_le_card_mul_sum
  rw [sum_coeff,zero_mul] at prod
  have cp : (0 : ℝ) < Fintype.card (Fin n) := by
    exact_mod_cast pos.trans size
  have e := nonneg_of_mul_nonneg_right prod cp
  have u := van_rest pos size (ind G)
  have v := (u.lin_mul (coeff r (nested (r-1) H))).mean (by decide)
  unfold linearGram linPart ip dot space
  unfold rest linPart at v
  simp only [sub_mul, avg_sub, avg_mul_left, avg_lin size.le (sum_coeff _ _), mul_zero,
    sub_zero, avg_mul_lin pos size (ind G) (sum_coeff _ _), sub_eq_zero] at v
  rw [← v]
  apply mul_nonneg (kap_pos_nat pos size).le
  simpa only [mul_comm] using e

theorem Pair.insert (h : Pair k r G H) {Y : Row n} (hy : 0 < H Y)
    {i : Fin n} (hi : i ∉ Y) : insert i Y ∈ G := by
  classical
  exact (mem_filter.mp (h.support Y hy)).2.1 i hi

theorem Pair.off (h : Pair k r G H) {X : Row n} (hx : X ∉ G)
    {i : Fin n} (hi : i ∈ X) : H (X.erase i) = 0 := by
  refine le_antisymm (le_of_not_gt fun p => hx ?_) (h.range _).1
  simpa only [insert_erase hi] using h.insert p (notMem_erase i X)

end Erdos1020.Slice
end
end FileChordWeights

/- Erdos1020General/ChordDensity.lean -/
section FileChordDensity
/-! Counting and density normalizations used in the two row restrictions.
For a smaller problem with k rows, q = kr-1. The target is the success
probability on the lower layer of its star. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r q : ℕ} {G : Family n} {H : Row n → ℝ} {X : Row n}

def target (k r : ℕ) : ℝ :=
  (Twin.star (k*r-1) (k-1) (r-1) : ℝ) / (k*r-1).choose (r-1)
def failure (k r : ℕ) : ℝ :=
  (((k*r-1)-(k-1)).choose r : ℝ) / (k*r-1).choose r

def lowWeight (k r : ℕ) : ℝ := failure k r / (target k r + failure k r)
def upWeight (k r : ℕ) : ℝ := 1 - lowWeight k r

def Score (k r : ℕ) (g h : ℝ) :=
  upWeight k r * g + lowWeight k r * h

def Comparison (k r : ℕ) : Prop :=
  let q := k*r-1
  ∀ u v : ℕ, u * Twin.star q (k-1) (r-1) + v * (q-(k-1)).choose r ≤
      q.choose r * Twin.star q (k-1) (r-1) →
    Score k r ((u:ℝ) / q.choose r) ((v:ℝ) / q.choose (r-1)) ≤ upWeight k r

def upperTest (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  blend r G H (upWeight k r) (lowWeight k r)

def Positives (H : Row n → ℝ) : Family n := univ.filter (fun Y => 0 < H Y)

theorem target_nonneg (k r : ℕ) : 0 ≤ target k r := by unfold target; positivity

theorem failure_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < failure k r := by
  have room := ChordCut.room hk hr rfl
  exact div_pos (by exact_mod_cast Nat.choose_pos room)
    (by exact_mod_cast Nat.choose_pos (room.trans (Nat.sub_le _ _)))

theorem low_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < lowWeight k r :=
  div_pos (failure_pos hk hr) (add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr))

theorem up_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    upWeight k r = target k r / (target k r + failure k r) := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr)
  rw [upWeight,lowWeight,one_sub_div pos.ne',add_sub_cancel_right]

theorem up_nonneg (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 ≤ upWeight k r := by
  rw [up_eq hk hr]
  exact div_nonneg (target_nonneg k r) (add_nonneg (target_nonneg k r) (failure_pos hk hr).le)

theorem comparison (hk : 2 ≤ k) (hr : 2 ≤ r) : Comparison k r := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr)
  have size := (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have a : (0:ℝ) < (k*r-1).choose r := by exact_mod_cast Nat.choose_pos size
  have b : (0:ℝ) < (k*r-1).choose (r-1) := by
    exact_mod_cast Nat.choose_pos (show r-1 ≤ k*r-1 by omega)
  dsimp only [Comparison]
  intro u v h
  have le : (u:ℝ) * Twin.star (k*r-1) (k-1) (r-1) + v * ((k*r-1)-(k-1)).choose r ≤
      ((k*r-1).choose r : ℝ) * Twin.star (k*r-1) (k-1) (r-1) := by exact_mod_cast h
  rw [Score, up_eq hk hr, lowWeight]
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_add, ← mul_assoc, ← mul_assoc _ (_ / (target _ _ + failure _ _)),
    mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne']
  unfold target failure
  field_simp
  linarith only [le]

theorem Pair.pos_sub (h : Pair k r G H) : Positives H ⊆ Twin.eligible k r G :=
  fun _ m => h.support _ (mem_filter.mp m).2

theorem Pair.pos_uniform (h : Pair k r G H) : ∀ Y ∈ Positives H, Y.card = r-1 := by
  classical
  exact fun _ m => Twin.in_layer.mp (mem_filter.mp (h.pos_sub m)).1

theorem Pair.dom (h : Pair k r G H) (Y) : H Y ≤ ind (Positives H) Y := by
  by_cases p : 0 < H Y
  · rw [ind, ite_eq_left (show Y ∈ Positives H from mem_filter.mpr ⟨mem_univ _,p⟩)]
    exact (h.range Y).2
  rw [ind, ite_eq_right (show Y ∉ Positives H from fun m => p (mem_filter.mp m).2)]
  exact le_of_not_gt p

theorem K_count (ug : ∀ Y ∈ G, Y.card = r) (X : Row n) :
    K r univ (ind G) X = ((G.filter (Disjoint X)).card : ℝ) / Xᶜ.card.choose r := by
  have eq : ((univ \ X).powersetCard r).filter (· ∈ G) = G.filter (Disjoint X) := by
    ext Y
    rw [mem_filter, mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm]
    exact ⟨fun h => ⟨h.2,h.1.1.2⟩,fun h => ⟨⟨⟨subset_univ _,h.2⟩,ug _ h.1⟩,h.1⟩⟩
  rw [K,avg]
  simp only [ind, ← sum_filter, layer, eq, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
  rfl

theorem K_nested {S : Finset (Fin n)} (hr : r ≤ (S \ X).card) (H : Row n → ℝ) :
    K r S (nested (r-1) H) X = K (r-1) S H X :=
  avg_inc_marginal hr (Nat.sub_le _ _) H

theorem K_test (hr : r ≤ Xᶜ.card) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    K r univ (upperTest k r G H) X = Score k r (K r univ (ind G) X) (K (r-1) univ H X) := by
  unfold upperTest blend Score
  rw [K, avg_add, avg_mul_left, avg_mul_left]
  exact congrArg (fun z => upWeight k r * K r univ (ind G) X + lowWeight k r * z)
    (K_nested (X := X) (S := univ) hr H)

end Erdos1020.Slice
end
end FileChordDensity

/- Erdos1020General/ChordSplit.lean -/
section FileChordSplit
/-! Any lower row may be inserted into the upper family, so the density
of the lower family is bounded by the density of every upper link. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {q d n r : ℕ} {G H : Family n}

def density (r : ℕ) (G : Family n) := (G.card : ℝ) / n.choose r

def LinkBound (q d : ℕ) : Prop :=
  ∀ (G H : Family (q+1)), (∀ X ∈ G, X.card = d+1) → (∀ Y ∈ H, Y.card = d) →
    Twin.Completes G H → density d H ≤ density d (Twin.part G true)

theorem density_mean (u : ∀ X ∈ G, X.card = r) :
    density r G = avg (space r (Fin n)) (ind G) := by
  simpa [K, density, space] using (K_count u ∅).symm

theorem completes_superset (h : Twin.Completes G H) {X Y : Row n}
    (hy : Y ∈ H) (sub : Y ⊆ X) (num : X.card = Y.card+1) : X ∈ G := by
  have ne : ¬ X ⊆ Y := fun v => by have := card_le_card v; omega
  obtain ⟨i,hi,off⟩ := not_subset.mp ne
  have eq := eq_of_subset_of_card_le (insert_subset hi sub)
    (by rw [card_insert_of_notMem off,num])
  exact eq ▸ h _ hy i off

theorem density_shadow (hr : 1 ≤ r) (hn : r ≤ n)
    (u : ∀ X ∈ G, X.card = r) (v : ∀ Y ∈ H, Y.card = r-1) (h : Twin.Completes G H) :
    density (r-1) H ≤ density r G := by
  have e : r ≤ (univ : Finset (Fin n)).card := by simpa
  rw [density_mean u, density_mean v, space, ← avg_inc_marginal e (Nat.sub_le r 1)]
  refine avg_mono fun X hx => ?_
  have size := (mem_powersetCard.mp hx).2
  have ne : (layer (r-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (ind G X)]
  refine avg_mono fun Y hy => ?_
  by_cases hh : Y ∈ H
  · have g := completes_superset h hh (mem_powersetCard.mp hy).1
      (by rw [size,v _ hh,Nat.sub_add_cancel hr])
    simp [ind,hh,g]
  simp [ind,hh]
  split <;> norm_num

theorem completes_sections {G H : Family (q+1)} (ins : Twin.Completes G H) :
    Twin.part H false ⊆ Twin.part G true ∧
    Twin.Completes (Twin.part G true) (Twin.part H true) := by
  constructor
  · intro Y hy
    exact Twin.mem_part.mpr (ins _ (Twin.mem_part.mp hy) (Fin.last q) (by simp [Twin.liftEdge]))
  intro Y hy i off
  have h := ins _ (Twin.mem_part.mp hy) i.castSucc (by rwa [Twin.old])
  rw [Twin.mem_part]
  simp only [Twin.liftEdge, ↓reduceIte, map_insert, insert_comm (Fin.last q)] at h ⊢
  exact h

theorem link_bound (hd : 1 ≤ d) (hq : d ≤ q) : LinkBound q d := by
  intro G H ug uh ins
  obtain ⟨inc,com⟩ := completes_sections ins
  have g := Twin.link_uniform ug
  have h : ∀ Y ∈ Twin.part H true, Y.card = d-1 :=
    Twin.link_uniform (by rwa [Nat.sub_add_cancel hd])
  have sh := density_shadow hd hq g h com
  have c := card_le_card inc
  have v : ((Twin.part H false).card : ℝ) ≤ (Twin.part G true).card := by exact_mod_cast c
  have p : (0 : ℝ) < q.choose d := by exact_mod_cast Nat.choose_pos hq
  have t : (0 : ℝ) < q.choose (d-1) := by exact_mod_cast Nat.choose_pos (show d-1 ≤ q by omega)
  have size : (q+1).choose d = q.choose (d-1) + q.choose d := by
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hd] using Nat.choose_succ_succ q (d-1)
  unfold density at sh ⊢
  rw [Twin.split_card H,size,Nat.cast_add,Nat.cast_add]
  rw [div_le_div_iff₀ t p] at sh
  rw [div_le_div_iff₀ (add_pos t p) p]
  linarith only [mul_le_mul_of_nonneg_right v p.le,sh]

theorem density_split {G : Family (q+1)} (hd : 1 ≤ d) (hq : d ≤ q) :
    density d G = (1 - (d:ℝ)/(q+1)) * density d (Twin.part G false) +
      (d:ℝ)/(q+1) * density (d-1) (Twin.part G true) := by
  have p : (0 : ℝ) < q.choose d := by exact_mod_cast Nat.choose_pos hq
  have t : (0 : ℝ) < q.choose (d-1) := by exact_mod_cast Nat.choose_pos (show d-1 ≤ q by omega)
  have y : (0 : ℝ) < (q+1).choose d := by exact_mod_cast Nat.choose_pos (show d ≤ q+1 by omega)
  have sum : ((q+1).choose d : ℝ) = q.choose (d-1) + (q.choose d : ℝ) := by
    exact_mod_cast (show (q+1).choose d = q.choose (d-1) + q.choose d by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hd] using Nat.choose_succ_succ q (d-1))
  have link : (q+1:ℝ) * (q.choose (d-1) : ℝ) = (d:ℝ) * (q+1).choose d := by
    exact_mod_cast (show (q+1)*q.choose (d-1) = d * (q+1).choose d by
      rw [Nat.mul_comm d]
      simpa only [Nat.sub_add_cancel hd] using Nat.add_one_mul_choose_eq q (d-1))
  have e : (d:ℝ)/(q+1) = q.choose (d-1) / ((q+1).choose d : ℝ) :=
    (div_eq_div_iff (by positivity) y.ne').mpr (by linarith only [link])
  have e' : 1 - (d:ℝ)/(q+1) = q.choose d / ((q+1).choose d : ℝ) := by
    rw [e,one_sub_div y.ne',sum,add_sub_cancel_left]
  rw [e',e]
  unfold density
  rw [Twin.split_card G,Nat.cast_add]
  field_simp

end Erdos1020.Slice
end
end FileChordSplit
