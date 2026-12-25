module

public import Vendor.Erdos1020General.Group01TwinShift
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Sort
public import Vendor.EMC.SpectralRatio
public import Vendor.EMC.SpectralMixed

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/SliceStars.lean -/
section FileSliceStars
/-! Strict star bounds and the upper shadow. All ranks are on the same ground set.
The upper-shadow construction adapts HighShadow (Rasmus Hjulskov, 2026,
MIT notice in TwinColex.lean). The shadow argument is the fractional form of strict Kruskal–Katona, via Twin.link_chord. -/

namespace Erdos1020
open Finset Twin

def starSize (k n r : ℕ) := star n (k-1) r

variable {k n r b : ℕ} {F : Family n}

def Covered (k : ℕ) (F : Family n) : Prop :=
  ∃ T : Finset (Fin n), T.card = k-1 ∧ ∀ a ∈ F, ¬ Disjoint a T

def IsStar (k r : ℕ) (F : Family n) : Prop :=
  ∃ T : Finset (Fin n), T.card = k-1 ∧ ∀ a, a ∈ F ↔ a.card = r ∧ ¬ Disjoint a T

/-- At or above the star size the only admissible families are full stars. -/
def StarUnique (k n r : ℕ) : Prop :=
  ∀ F : Family n, (∀ a ∈ F, a.card = r) → ¬ F.HasHypergraphMatching k →
    starSize k n r ≤ F.card → IsStar k r F

private lemma model (T : Finset (Fin n)) (ht : T.card = k-1) (r : ℕ) :
    ∃ G : Family n, G.card = starSize k n r ∧
      ∀ a, a ∈ G ↔ a.card = r ∧ ¬ Disjoint a T := by
  refine ⟨layer n r \ Tᶜ.powersetCard r, ?_, ?_⟩
  · rw [card_sdiff_of_subset (show Tᶜ.powersetCard r ⊆ layer n r from fun _ m =>
      in_layer.mpr (mem_powersetCard.mp m).2), layer_size, card_powersetCard, card_compl,
      Fintype.card_fin, ht]
    rfl
  · intro a
    rw [mem_sdiff, in_layer, mem_powersetCard, subset_compl_iff_disjoint_left, disjoint_comm]
    tauto

theorem IsStar.card (h : IsStar k r F) : F.card = starSize k n r := by
  obtain ⟨T, ht, m⟩ := h
  obtain ⟨G, sz, e⟩ := model T ht r
  rwa [show F = G by ext a; rw [m, e]]

theorem Covered.full (h : Covered k F) (u : ∀ a ∈ F, a.card = r)
    (big : starSize k n r ≤ F.card) : IsStar k r F := by
  obtain ⟨T, ht, hit⟩ := h
  obtain ⟨G, sz, e⟩ := model T ht r
  have sub : F ⊆ G := fun a m => (e a).mpr ⟨u a m, hit a m⟩
  exact ⟨T, ht, (eq_of_subset_of_card_le sub (sz.le.trans big)).symm ▸ e⟩

theorem StarUnique.le (h : StarUnique k n r) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) : F.card ≤ starSize k n r := by
  rcases le_total F.card (starSize k n r) with small | big
  · exact small
  exact (h F u free big).card.le

theorem StarUnique.eq_iff (h : StarUnique k n r) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) : F.card = starSize k n r ↔ IsStar k r F :=
  ⟨fun e => h F u free e.ge, IsStar.card⟩

theorem StarUnique.margin (h : StarUnique k n r) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) (unc : ¬ Covered k F) :
    F.card < starSize k n r := by
  by_contra! big
  obtain ⟨T, ht, e⟩ := h F u free big
  exact unc ⟨T, ht, fun a m => ((e a).mp m).2⟩

def upperShadow (r : ℕ) (F : Family n) : Family n :=
  (layer n (r+1)).filter fun b => ∃ a ∈ F, a ⊆ b

/-- Positive rank is necessary. Distinct disjoint extensions have distinct witnesses. -/
theorem upperShadow_free (hr : 1 ≤ r) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) : ¬ (upperShadow r F).HasHypergraphMatching k := by
  rintro ⟨M, sub, num, ds⟩
  have pick : ∀ b ∈ M, ∃ a ∈ F, a ⊆ b := fun _ h => (mem_filter.mp (sub h)).2
  choose! g hg inc using pick
  have inj : Set.InjOn g (M : Set (Finset (Fin n))) := by
    intro b hb c hc eq
    by_contra ne
    obtain ⟨x, hx⟩ := card_pos.mp ((u _ (hg b hb)).symm ▸ hr : 0 < (g b).card)
    have d := (ds hb hc ne).mono (inc b hb) (inc c hc)
    exact disjoint_left.mp d hx (eq ▸ hx)
  apply free
  refine ⟨M.image g, ?_, (card_image_iff.mpr inj).trans num, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact hg b hb
  intro a ha b hb ne
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  exact (ds hx hy fun e => ne (congrArg g e)).mono (inc x hx) (inc y hy)

theorem upperShadow_uncovered (room : r + (k-1) < n) (u : ∀ a ∈ F, a.card = r)
    (unc : ¬ Covered k F) : ¬ Covered k (upperShadow r F) := by
  rintro ⟨T, t, hit⟩
  apply unc
  refine ⟨T, t, ?_⟩
  intro a ha dis
  have small : (a ∪ T).card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint dis, u _ ha, t]
    exact room
  obtain ⟨x, _, out⟩ := exists_mem_notMem_of_card_lt_card small
  rw [mem_union, not_or] at out
  exact hit (insert x a) (mem_filter.mpr ⟨in_layer.mpr (by rw [card_insert_of_notMem out.1,
    u _ ha]), a, ha, subset_insert _ _⟩) (disjoint_insert_left.mpr ⟨out.2, dis⟩)

/-- Strict binomial shadow bound. Interpolate between b and n with
a positive weight on n small enough to cost at most one extra set. -/
theorem strict_shadow (hr : 1 ≤ r) (room : r+1 ≤ b) (bn : b < n)
    (u : (F : Set (Finset (Fin n))).Sized (r+1)) (many : b.choose (r+1) < F.card) :
    b.choose r < (Finset.shadow F).card := by
  let p := n.choose (r+1)
  have line : 1 * n.choose (r+1) + p * b.choose (r+1) ≤ (1+p) * F.card := by
    have h := Nat.mul_le_mul_left p (show b.choose (r+1)+1 ≤ F.card from many)
    unfold p at *
    linarith only [h, Nat.zero_le F.card]
  have low := shadow_chord room bn u many.le line
  have gt : b.choose r < n.choose r := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    apply lt_of_lt_of_le _ (Nat.choose_le_choose (d+1) bn)
    rw [Nat.choose_succ_succ']
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  by_contra! h
  linarith only [gt, low, Nat.mul_le_mul_left (1+p) h]

/-- Use the fraction |∇F| / (1 + |∇F|) in the shadow chord. A strict deficit
at the upper rank forces a strict deficit below, even when it is just one. -/
theorem shadow_down_one (hk : 2 ≤ k) (hr : 1 ≤ r) (room : r+1 ≤ n-(k-1))
    (top : StarUnique k n (r+1)) : StarUnique k n r := by
  intro F u free big
  apply Covered.full _ u big
  by_contra unc
  let G := upperShadow r F
  have ug : ∀ a ∈ G, a.card = r+1 := fun _ m => in_layer.mp (mem_filter.mp m).1
  have small : G.card < star n (k-1) (r+1) :=
    top.margin ug (upperShadow_free hr u free) (upperShadow_uncovered (by omega) u unc)
  have ins : Completes G F := fun a ha x hx =>
    mem_filter.mpr ⟨in_layer.mpr (by rw [card_insert_of_notMem hx, u _ ha]), a, ha, subset_insert _ _⟩
  have bound := link_chord room (by omega) (show 0 < 1+G.card by omega) ug u ins
    (by rw [Nat.mul_comm G.card]; exact Nat.mul_le_mul_right _ (by omega))
  change star n (k-1) r ≤ F.card at big
  have pos : 0 < star n (k-1) r := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have h := Nat.choose_le_choose (d+1) (show n-(k-1)+1 ≤ n by omega)
    rw [Nat.choose_succ_succ'] at h
    have := Nat.choose_pos (show d ≤ n-(k-1) by omega)
    exact Nat.sub_pos_of_lt ((Nat.lt_add_of_pos_left this).trans_le h)
  exact (Nat.mul_lt_mul_of_pos_right (show G.card < 1+G.card by omega) pos).not_ge
    ((Nat.mul_le_mul_left _ big).trans bound)

theorem shadow_down_all (hk : 2 ≤ k) (hr : 1 ≤ r) (le : r ≤ b) (room : b ≤ n-(k-1))
    (top : StarUnique k n b) : StarUnique k n r := by
  induction b, le using Nat.le_induction with
  | base => exact top
  | succ b hb ih => exact ih (by omega) (shadow_down_one hk (by omega) room top)

end Erdos1020

end FileSliceStars

/- Erdos1020General/ChordEquality.lean -/
section FileChordEquality
/-! The equality hypotheses concern only the deletion at kr points.
The link and all later sections will follow by insertion and counting. -/

namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r q : ℕ} {F : Family n}

def Clique (q r : ℕ) (F : Family n) : Prop :=
  ∃ S : Finset (Fin n), S.card = q ∧ ∀ X, X ∈ F ↔ X ⊆ S ∧ X.card = r

def Model (k r : ℕ) (F : Family n) : Prop :=
  Clique (k*r-1) r F ∨ IsStar k r F

def TightChord (k r q : ℕ) : Prop :=
  ∀ G H : Family q, IsLeftShifted G → (∀ X ∈ G, X.card = r) →
    IsLeftShifted H → H ⊆ eligible k r G →
    G.card * star q (k-1) (r-1) + H.card * (q-(k-1)).choose r =
      q.choose r * star q (k-1) (r-1) → G = layer q r ∨ IsStar k r G

def Reverse (n k r : ℕ) : Prop :=
  ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
    ∀ i j : Fin n, i < j → Model k r (𝓒 {i} {j} F) → Model k r F

def Statement (n k r : ℕ) : Prop :=
  ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
    F.card = emcBound n r k → Model k r F

def AtEquality (k r q c p : ℕ) (F : Family n) : Prop :=
  (c+p)*F.card = c*q.choose r + p*star n (k-1) r →
    (p = 0 ∧ Clique q r F) ∨ (c = 0 ∧ IsStar k r F)

def Tower (n k d q : ℕ) (F : Family (n+1)) : Prop :=
  ∃ c p : ℕ, 0 < c+p ∧
    (c+p) * (part F false).card ≤ c * q.choose (d+2) + p * star n (k-1) (d+2) ∧
    (c+p) * (part F true).card ≤ p * star n (k-1) (d+1) ∧
    AtEquality k (d+2) q c p F

end Erdos1020.Rigidity
end FileChordEquality

/- Erdos1020General/KneserStep.lean -/
section FileKneserStep
/-! Connectivity and packing used in both reverse shifts. The packing
argument follows SliceShifting, specialized to the present dependencies. -/

namespace Erdos1020.Rigidity
open Finset
variable {k n r t : ℕ} {F : Family n} {a T W : Finset (Fin n)}

/-- In a ground set of size more than 2t, a property of t-sets
closed under taking disjoint neighbours is constant. -/
theorem kneser (hw : 2*t < W.card) {P : Finset (Fin n) → Prop}
    (step : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = t → Y.card = t →
      Disjoint X Y → P X → P Y)
    {A B : Finset (Fin n)} (a : A ⊆ W) (b : B ⊆ W) (ca : A.card = t)
    (cb : B.card = t) (ha : P A) : P B := by
  classical
  let L := (W.powersetCard t).filter P
  obtain ⟨X,hx,best⟩ := L.exists_min_image (fun x => (x \ B).card)
    ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a,ca⟩,ha⟩⟩
  obtain ⟨mx,px⟩ := mem_filter.mp hx
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp mx
  by_cases e : X = B
  · exact e ▸ px
  obtain ⟨x,xx,xb⟩ := not_subset.mp (show ¬ X ⊆ B from
    fun h => e (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨y,yb,yx⟩ := not_subset.mp (show ¬ B ⊆ X from
    fun h => e (eq_of_subset_of_card_le h (by omega)).symm)
  have sw : insert y X ⊆ W := insert_subset (b yb) sub
  have room : t ≤ (W \ insert y X).card := by
    rw [card_sdiff_of_subset sw,card_insert_of_notMem yx,sz]
    omega
  obtain ⟨Z,hz,cz⟩ := exists_subset_card_eq room
  obtain ⟨zw,off⟩ := subset_sdiff.mp hz
  have pz := step X Z sub zw sz cz (off.symm.mono_left (subset_insert _ _)) px
  let Y := insert y (X.erase x)
  have sy : Y ⊆ insert y X := insert_subset_insert y (erase_subset _ _)
  have cy : Y.card = t := by
    unfold Y
    rw [card_insert_of_notMem (fun m => yx (mem_of_mem_erase m)),card_erase_add_one xx,sz]
  have py := step Z Y zw (sy.trans sw) cz cy (off.mono_right sy) pz
  have minimal := best Y (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sy.trans sw,cy⟩,py⟩)
  have dec : Y \ B ⊆ (X \ B).erase x := by
    intro z hz
    obtain ⟨zy,zb⟩ := mem_sdiff.mp hz
    obtain ⟨zx,zX⟩ := mem_erase.mp ((mem_insert.mp zy).resolve_left (fun h => zb (h.symm ▸ yb)))
    exact mem_erase.mpr ⟨zx,mem_sdiff.mpr ⟨zX,zb⟩⟩
  exact ((card_erase_lt_of_mem (mem_sdiff.mpr ⟨xx,xb⟩)).not_ge
    (minimal.trans (card_le_card dec))).elim

theorem matching_insert (ha : a ∈ F) (pos : a.Nonempty)
    (h : (F.filter fun b => Disjoint b a).HasHypergraphMatching k) :
    F.HasHypergraphMatching (k+1) := by
  obtain ⟨M, sub, num, pair⟩ := h
  have off : ∀ b ∈ M, Disjoint b a := fun _ m => (mem_filter.mp (sub m)).2
  have out : a ∉ M := fun m => pos.elim (fun _ hx => disjoint_left.mp (off _ m) hx hx)
  refine ⟨insert a M, insert_subset ha (sub.trans (filter_subset _ _)),
    by rw [card_insert_of_notMem out, num], ?_⟩
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl | mx <;> rcases mem_insert.mp hy with rfl | my
  · exact (ne rfl).elim
  · exact (off _ my).symm
  · exact off _ mx
  exact pair mx my ne

theorem pack (hr : 1 ≤ r) {U : Finset (Fin n)} (sub : T ⊆ U)
    (room : T.card * r ≤ U.card)
    (full : ∀ a ⊆ U, a.card = r → ¬ Disjoint a T → a ∈ F) :
    F.HasHypergraphMatching T.card := by
  induction T using Finset.induction_on generalizing U F with
  | empty => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | @insert x T out ih =>
    rw [card_insert_of_notMem out] at room ⊢
    rw [Nat.succ_mul] at room
    obtain ⟨hx, st⟩ := insert_subset_iff.mp sub
    have cap : T.card ≤ T.card*r := by simpa using Nat.mul_le_mul_left T.card hr
    obtain ⟨a, xa, au, ca⟩ := exists_subsuperset_card_eq
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx, out⟩))
      (by simpa using hr : ({x} : Finset (Fin n)).card ≤ r)
      (by rw [card_sdiff_of_subset st]; omega : r ≤ (U \ T).card)
    have m := singleton_subset_iff.mp xa
    obtain ⟨su, d⟩ := subset_sdiff.mp au
    apply matching_insert (full a su ca (fun h => disjoint_left.mp h m (mem_insert_self _ _))) ⟨x,m⟩
    refine ih (U := U \ a) (subset_sdiff.mpr ⟨st,d.symm⟩)
      (by rw [card_sdiff_of_subset su, ca]; omega) ?_
    intro b sb cb hit
    obtain ⟨s, dis⟩ := subset_sdiff.mp sb
    exact mem_filter.mpr ⟨full _ s cb (fun h => hit (h.mono_right (subset_insert _ _))), dis⟩

end Erdos1020.Rigidity
end FileKneserStep

/- Erdos1020General/GraphChord.lean -/
section FileGraphChord
/-! The two-layer inequality for graphs. A missing pair on the reverse
diagonal of a shifted graph excludes a whole family of pairs above it. -/

namespace Erdos1020
open Finset Twin
namespace GraphChord

variable {n k : ℕ} {G H : Family n}

/-- Lower both endpoints, preserving their order. -/
lemma lower (sh : IsLeftShifted G) {a b u v : Fin n} (ab : a < b)
    (uv : u < v) (au : a ≤ u) (bv : b ≤ v) (hu : ({u,v} : Finset _) ∈ G) :
    ({a,b} : Finset _) ∈ G := by
  have av : a < v := lt_of_le_of_lt au uv
  have h : ({a,v} : Finset _) ∈ G := by
    rcases au.eq_or_lt with rfl | lt
    · exact hu
    have h := sh a u lt _ hu (by simp) (by simp [lt.ne, av.ne])
    rwa [erase_insert (by simp [uv.ne])] at h
  rcases bv.eq_or_lt with rfl | lt
  · exact h
  rw [pair_comm] at h ⊢
  have f := sh b v lt _ h (by simp) (by simp [lt.ne, ab.ne'])
  rwa [erase_insert (by simp [av.ne'])] at f

private def skip (w : Fin n) (i : ℕ) : ℕ := if i < w.val then i else i+1

private lemma strict (w : Fin n) : StrictMono (skip w) := by
  intro i j ij
  unfold skip
  split_ifs <;> omega

/-- In the absence of a perfect matching off w, a pair {i,n−i} is missing. -/
theorem pivot (nk : n = 2*k-1) (sh : IsLeftShifted G) (w : Fin n)
    (free : ¬ (G.filter fun e => Disjoint e {w}).HasHypergraphMatching (k-1)) :
    ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < k ∧ j.val = n-i.val ∧ ({i,j} : Finset _) ∉ G := by
  classical
  by_contra! contra
  let a : Fin (k-1) → Fin n := fun i =>
    ⟨skip w i.val, by unfold skip; split <;> omega⟩
  let b : Fin (k-1) → Fin n := fun i =>
    ⟨skip w (n-2-i.val), by unfold skip; split <;> omega⟩
  let e (i : Fin (k-1)) := ({a i, b i} : Finset (Fin n))
  have dis : ∀ i j, i ≠ j → Disjoint (e i) (e j) := by
    intro i j ne
    apply disjoint_left.mpr
    intro x h g
    simp only [e, mem_insert, mem_singleton] at h g
    rcases h with rfl | rfl <;> rcases g with g | g <;>
      have t := (strict w).injective (congrArg Fin.val g) <;> omega
  have inj : Function.Injective e := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (dis i j ne) (show a i ∈ e i by simp [e]) (by rw [← eq]; simp [e])
  apply free
  refine ⟨univ.image e, ?_, by rw [card_image_of_injective _ inj]; simp, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨?_, ?_⟩
    · let u : Fin n := ⟨i.val+1, by omega⟩
      let v : Fin n := ⟨n-1-i.val, by omega⟩
      have h := contra u v (by simp [u]) (by dsimp [u]; omega) (by dsimp [v,u]; omega)
      exact lower sh (show a i < b i from strict w (by omega)) (by change i.val + 1 < n-1-i.val; omega)
        (by change skip w i.val ≤ i.val+1; unfold skip; split <;> omega) (by change skip w (n-2-i.val) ≤ n-1-i.val; unfold skip; split <;> omega) h
    · have h (z : ℕ) : skip w z ≠ w.val := by unfold skip; split <;> omega
      have ha : a i ≠ w := fun he => h _ (congrArg Fin.val he)
      have hb : b i ≠ w := fun he => h _ (congrArg Fin.val he)
      simp [disjoint_singleton_right, e, ha.symm, hb.symm]
  · intro p hp q hq ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    exact dis i j (fun eq => ne (congrArg e eq))

lemma sorted {e : Finset (Fin n)} (h : e.card = 2) :
    ∃ a b, a < b ∧ e = {a,b} := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp h
  rcases ne.lt_or_gt with l | l
  · exact ⟨a,b,l,rfl⟩
  exact ⟨b,a,l,pair_comm a b⟩

lemma first {i j : Fin n} (sh : IsLeftShifted G) (ins : Completes G H)
    (uh : ∀ a ∈ H, a.card = 1) (ij : i < j) (miss : ({i,j} : Finset _) ∉ G) :
    H.card ≤ i.val := by
  have sub : H ⊆ powersetCard 1 (Iio i) := by
    intro e he
    obtain ⟨a,rfl⟩ := card_eq_one.mp (uh _ he)
    apply mem_powersetCard.mpr
    refine ⟨singleton_subset_iff.mpr (mem_Iio.mpr ?_),card_singleton a⟩
    by_contra! h
    apply miss
    rcases lt_or_ge a j with aj | ja
    · have h' := ins _ he j (by simp [aj.ne'])
      rw [pair_comm] at h'
      exact lower sh ij aj h le_rfl h'
    · have ia := lt_of_lt_of_le ij ja
      exact lower sh ij ia le_rfl ja (ins _ he i (by simp [ia.ne]))
  simpa only [card_powersetCard, Fin.card_Iio, Nat.choose_one_right] using card_le_card sub

lemma rectangle {i j : Fin n} (sh : IsLeftShifted G) (ug : ∀ e ∈ G, e.card = 2)
    (ij : i < j) (miss : ({i,j} : Finset _) ∉ G) :
    G.card + ((n-i.val).choose 2 - (j.val-i.val).choose 2) ≤ n.choose 2 := by
  let R := powersetCard 2 (Ici i) \ powersetCard 2 (Ico i j)
  have dis : Disjoint G R := by
    refine disjoint_left.mpr fun e he hr => ?_
    obtain ⟨a,b,ab,rfl⟩ := sorted (ug _ he)
    obtain ⟨h, r⟩ := mem_sdiff.mp hr
    have ia := mem_Ici.mp ((mem_powersetCard.mp h).1 (show a ∈ ({a,b} : Finset _) by simp))
    have jb : j ≤ b := by
      by_contra! bj
      apply r
      refine mem_powersetCard.mpr ⟨?_, ug _ he⟩
      simp only [insert_subset_iff, singleton_subset_iff, mem_Ico]
      exact ⟨⟨ia,ab.trans bj⟩,le_trans ia ab.le,bj⟩
    exact miss (lower sh ij ab ia jb he)
  have sub : G ∪ R ⊆ layer n 2 := by
    intro e he
    rw [in_layer]
    rcases mem_union.mp he with h | h
    · exact ug _ h
    exact (mem_powersetCard.mp (mem_sdiff.mp h).1).2
  have size := card_le_card sub
  have inc : powersetCard 2 (Ico i j) ⊆ powersetCard 2 (Ici i) := by
    intro e he
    obtain ⟨h,h'⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨fun _ h₁ => mem_Ici.mpr (mem_Ico.mp (h h₁)).1,h'⟩
  rw [card_union_of_disjoint dis, layer_size, show R.card = _ from card_sdiff_of_subset inc,
    card_powersetCard, card_powersetCard, Fin.card_Ici, Fin.card_Ico] at size
  exact size

lemma twice (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
  simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq n 1

private lemma area {i j : ℕ} (nk : n = 2*k-1)
    (hi : 1 ≤ i) (ik : i < k) (hj : j = n-i) :
    k*i ≤ ((n-i).choose 2 - (j-i).choose 2)*2 := by
  let z := j-i-1
  have p : n-i = z+1+i := by unfold z; omega
  have q : j-i = z+1 := by unfold z; omega
  have h : k ≤ z+1+i := by omega
  rw [Nat.sub_mul, twice, twice, p, q, show z+1+i-1 = z+i by omega, Nat.add_sub_cancel]
  have mm := Nat.mul_le_mul_right i h
  have m : k*i + (z+1)*z ≤ (z+1+i)*(z+i) := by nlinarith
  omega

theorem estimate (nk : n = 2*k-1) (sh : IsLeftShifted G)
    (ug : ∀ a ∈ G, a.card = 2) (uh : ∀ a ∈ H, a.card = 1) (ins : Completes G H)
    (free : ∀ a ∈ H, ¬ (G.filter fun b => Disjoint b a).HasHypergraphMatching (k-1)) :
    G.card * 2 + k * H.card ≤ n.choose 2 * 2 := by
  by_cases emp : H = ∅
  · have sub : G ⊆ layer n 2 := fun _ h => in_layer.mpr (ug _ h)
    simpa [emp,layer_size] using Nat.mul_le_mul_right 2 (card_le_card sub)
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨w,rfl⟩ := card_eq_one.mp (uh _ ha)
  obtain ⟨i,j,hi,ik,hj,miss⟩ := pivot nk sh w (free _ ha)
  have ij : i < j := by omega
  have b := Nat.mul_le_mul_left k (first sh ins uh ij miss)
  have h := area nk hi ik hj
  have f := rectangle sh ug ij miss
  omega

end GraphChord

/-- All forbidden matching sizes at rank two. -/
theorem ls_graph (k : ℕ) (hk : 2 ≤ k) : LSStatement k 2 := by
  rw [ls_iff_pairs]
  intro q s G H sh ug uh ins free
  have nk : q = 2*k-1 := by unfold q; omega
  have qs : q-s = k := by unfold s; omega
  have star_eq : Twin.star q s (2-1) = k-1 := by
    change q.choose 1 - (q-s).choose 1 = k-1
    rw [qs, Nat.choose_one_right, Nat.choose_one_right]
    omega
  rw [star_eq, qs]
  have bound := GraphChord.estimate nk sh ug uh ins free
  have h := Nat.mul_le_mul_right (k-1) bound
  have eq := congrArg (H.card * ·) (GraphChord.twice k)
  nlinarith

end Erdos1020
end FileGraphChord

/- Erdos1020General/K3Shift.lean -/
section FileK3Shift
/-! The guard is preserved by shifting, for every matching size.
The transposition argument adapts TwinEndGuard by Rasmus Hjulskov
(MIT notice in TwinColex.lean). -/

namespace Erdos1020.Twin
open Finset
variable {n k r : ℕ} {G : Family n} {i j : Fin n} {X : Finset (Fin n)}

/-- A forbidden pair outside a lower set gives a size-two matching. -/
theorem outside_pair {Y Z : Finset (Fin n)} (hx : X ∈ G) (hz : Z ∈ G)
    (ne : X ≠ Z) (d : Disjoint X Z) (dx : Disjoint X Y) (dz : Disjoint Z Y) :
    (G.filter fun A => Disjoint A Y).HasHypergraphMatching 2 := by
  refine ⟨{X,Z}, ?_, card_eq_two.mpr ⟨_, _, ne, rfl⟩, ?_⟩
  · rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨hx,dx⟩, mem_filter.mpr ⟨hz,dz⟩⟩
  intro A hA B hB ab
  simp only [mem_coe, mem_insert, mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    first | exact (ab rfl).elim | exact d | exact d.symm

private def transpose (i j : Fin n) (X : Finset (Fin n)) :=
  X.map (Equiv.swap i j).toEmbedding

private lemma twice_swap (X : Finset (Fin n)) : transpose i j (transpose i j X) = X := by
  rw [transpose, transpose, map_map, ← Equiv.trans_toEmbedding, Equiv.swap_swap]
  simp

private lemma swap_in (hi : i ∉ X) (hj : j ∈ X) :
    transpose i j X = insert i (X.erase j) := by
  have ne : j ≠ i := fun e => hi (e ▸ hj)
  ext z
  rw [transpose, mem_map_equiv, Equiv.symm_swap]
  by_cases zi : z = i
  · subst z; simp [hj]
  by_cases zj : z = j
  · subst z; simp [ne, hi]
  simp [Equiv.swap_apply_of_ne_of_ne zi zj, zi, zj]

private lemma shift_swap (sh : IsLeftShifted G) (lt : i < j) (m : X ∈ G) (hi : i ∉ X) :
    transpose i j X ∈ G := by
  by_cases hj : j ∈ X
  · rw [swap_in hi hj]
    exact sh i j lt X m hj hi
  suffices transpose i j X = X by rwa [this]
  ext z
  rw [transpose, mem_map_equiv, Equiv.symm_swap]
  by_cases zi : z = i
  · subst z; simp [hi, hj]
  by_cases zj : z = j
  · subst z; simp [hi, hj]
  rw [Equiv.swap_apply_of_ne_of_ne zi zj]

theorem eligible_shifted (sh : IsLeftShifted G) : IsLeftShifted (eligible k r G) := by
  classical
  intro i j lt Y hY hj hi
  obtain ⟨size, ins, free⟩ := mem_filter.mp hY
  rw [← swap_in hi hj]
  refine mem_filter.mpr ⟨in_layer.mpr ?_, ?_, ?_⟩
  · rw [transpose, card_map]
    exact in_layer.mp size
  · intro x hx
    by_cases xj : x = j
    · subst x
      rw [swap_in hi hj, insert_comm, insert_erase hj]
      exact ins i hi
    have xi : x ≠ i := by
      rw [swap_in hi hj] at hx
      exact fun e => hx (e.symm ▸ mem_insert_self _ _)
    have xm : x ∉ Y := by
      rw [swap_in hi hj] at hx
      exact fun m => hx (mem_insert_of_mem (mem_erase.mpr ⟨xj, m⟩))
    have moved := shift_swap sh lt (ins x xm) (by simp [xi.symm, hi])
    simpa [transpose, Equiv.swap_apply_of_ne_of_ne xi xj] using moved
  rintro ⟨M, sub, count, pair⟩
  apply free
  refine ⟨M.image (transpose i j), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨X, m, rfl⟩ := mem_image.mp ha
    obtain ⟨g, d⟩ := mem_filter.mp (sub m)
    have off : i ∉ X := by
      rw [swap_in hi hj] at d
      exact disjoint_left.mp d.symm (mem_insert_self _ _)
    have ds : Disjoint (transpose i j X) (transpose i j (transpose i j Y)) :=
      (disjoint_map _).mpr d
    rw [twice_swap] at ds
    exact mem_filter.mpr ⟨shift_swap sh lt g off, ds⟩
  · rw [card_image_of_injective _ (Function.LeftInverse.injective
      (g := transpose i j) twice_swap), count]
  intro a ha b hb ne
  obtain ⟨X, x, rfl⟩ := mem_image.mp ha
  obtain ⟨Y, y, rfl⟩ := mem_image.mp hb
  exact (disjoint_map _).mpr (pair x y (fun e => ne (congrArg _ e)))

end Erdos1020.Twin

end FileK3Shift

/- Erdos1020General/K3Chord.lean -/
section FileK3Chord
/-!
# Where the three-member chord still needs a proof

A single lower-layer set forces at least half the middle layer of its
complement to be missing. At rank two this and shadow interpolation
suffice. At higher ranks the same calculation removes both ends of the
range of upper-layer sizes. This module is independent of the EMC proof.
-/

namespace Erdos1020
open Finset Twin

namespace Twin
variable {q r : ℕ} {G H : Family q}

/-- Given a guard at Y, pair up the r-sets on its complement. At most
one member of each complementary pair can occur in G. -/
theorem guard_half (hr : 1 ≤ r) {Y : Finset (Fin q)} (size : Yᶜ.card = 2*r)
    (guard : ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2) :
    2 * (Yᶜ.powersetCard r ∩ G).card ≤ (2*r).choose r := by
  let L := Yᶜ.powersetCard r
  have count : (L ∩ G).card ≤ (L \ G).card := by
    apply card_le_card_of_injOn (fun X => Yᶜ \ X)
    · intro X hX
      obtain ⟨hl, hg⟩ := mem_inter.mp hX
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp hl
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset sub, size, sz]
        omega
      intro h
      have d : Disjoint X (Yᶜ \ X) := disjoint_left.mpr fun _ m p => (mem_sdiff.mp p).2 m
      have ne := d.ne (show X ≠ ⊥ from (card_pos.mp (sz.symm ▸ hr : 0 < X.card)).ne_empty)
      exact guard (outside_pair hg h ne d (subset_compl_iff_disjoint_right.mp sub)
        (subset_compl_iff_disjoint_right.mp sdiff_subset))
    · intro X hX Z hZ eq
      exact (Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_inter.mp hX).1).1).symm.trans
        ((congrArg (fun A => Yᶜ \ A) eq).trans
          (Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_inter.mp hZ).1).1))
  have split := card_sdiff_add_card_inter L G
  have sz : L.card = (2*r).choose r := by simp only [L, card_powersetCard, size]
  change 2 * (L ∩ G).card ≤ _
  omega

theorem guard_missing (hr : 1 ≤ r) (pop : q = 3*r-1)
    (ug : ∀ X ∈ G, X.card = r) (uh : ∀ Y ∈ H, Y.card = r-1)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (active : H.Nonempty) :
    2 * G.card + (2*r).choose r ≤ 2 * q.choose r := by
  obtain ⟨Y, hY⟩ := active
  have size : Yᶜ.card = 2*r := by rw [card_compl, Fintype.card_fin, uh _ hY]; omega
  have half := guard_half hr size (guard _ hY)
  have union : Yᶜ.powersetCard r ∪ G ⊆ layer q r :=
    union_subset (fun _ m => in_layer.mpr (mem_powersetCard.mp m).2)
      (fun X m => in_layer.mpr (ug X m))
  have cap := card_le_card union
  rw [layer_size] at cap
  have eq := card_union_add_card_inter (Yᶜ.powersetCard r) G
  rw [card_powersetCard, size] at eq
  omega

/-- Count ordered disjoint pairs by either coordinate. -/
private lemma swap_count (A B : Family q) :
    (∑ X ∈ A, (B.filter fun Y => Disjoint X Y).card) =
      ∑ Y ∈ B, (A.filter fun X => Disjoint Y X).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by simp [disjoint_comm]

/-- At most half a layer can be intersecting when two members fit.
Each member has the same positive number of disjoint neighbors. -/
private lemma half_intersecting {S : Finset (Fin q)} (space : 2*r ≤ S.card)
    (sub : H ⊆ S.powersetCard r)
    (inter : ∀ Y ∈ H, ∀ Z ∈ H, ¬Disjoint Y Z) :
    2 * H.card ≤ S.card.choose r := by
  let L := S.powersetCard r
  let d := (S.card-r).choose r
  have deg (X) (m : X ∈ L) : (L.filter fun Y => Disjoint X Y).card = d := by
    obtain ⟨inc, sz⟩ := mem_powersetCard.mp m
    have e : L.filter (Disjoint X) = (S \ X).powersetCard r := by
      ext Y
      simp only [L, mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm (a := Y)]
      tauto
    rw [e, card_powersetCard, card_sdiff_of_subset inc, sz]
  have low (X) (m : X ∈ H) : ((L \ H).filter fun Y => Disjoint X Y).card = d := by
    rw [← deg X (sub m)]
    congr 1
    ext Y
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,fun v => inter _ m _ v h.2⟩,h.2⟩⟩
  have bound : H.card*d ≤ (L \ H).card*d := by
    rw [← sum_const_nat low, swap_count]
    calc
      _ ≤ ∑ _X ∈ L \ H, d := sum_le_sum fun X m =>
        (card_le_card (filter_subset_filter _ sub)).trans_eq (deg X (mem_sdiff.mp m).1)
      _ = _ := by simp
  have le := Nat.le_of_mul_le_mul_right bound (Nat.choose_pos (by omega))
  have split := card_sdiff_add_card_eq_card sub
  change (L \ H).card + H.card = _ at split
  rw [card_powersetCard] at split
  omega

/-- If all disjoint lower pairs outside a missing row are confined to
rows in E, then 2|H| ≤ |missing| + |E|. The guard alone suffices.
In particular E may be empty when H is intersecting. -/
theorem guard_incidence (hr : 2 ≤ r) (pop : q = 3*r-1)
    (ug : ∀ X ∈ G, X.card = r) (uh : ∀ Y ∈ H, Y.card = r-1)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (E : Family q) (cover : ∀ X ∈ layer q r \ G, X ∉ E →
      ∀ Y ∈ H, ∀ Z ∈ H, Disjoint X Y → Disjoint X Z → ¬ Disjoint Y Z) :
    G.card + 2 * H.card ≤ q.choose r + E.card := by
  let D := layer q r \ G
  let m := (2*r-1).choose (r-1)
  have low (Y) (hy : Y ∈ H) : m ≤ (D.filter fun X => Disjoint Y X).card := by
    have sz : Yᶜ.card = 2*r := by rw [card_compl,Fintype.card_fin,uh _ hy]; omega
    have half := guard_half (by omega) sz (guard Y hy)
    have split := card_sdiff_add_card_inter (Yᶜ.powersetCard r) G
    rw [card_powersetCard, sz] at split
    have eq : (2*r).choose r = m+m := by
      have step := Nat.choose_succ_succ (2*r-1) (r-1)
      rw [show (2*r-1).succ = 2*r by omega, show (r-1).succ = r by omega,
        ← Nat.choose_symm (show r ≤ 2*r-1 by omega), show 2*r-1-r = r-1 by omega] at step
      exact step
    refine le_trans (show m ≤ (Yᶜ.powersetCard r \ G).card by omega) (card_le_card ?_)
    intro X hx
    obtain ⟨inc, off⟩ := mem_sdiff.mp hx
    obtain ⟨sub, card⟩ := mem_powersetCard.mp inc
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨in_layer.mpr card, off⟩,
      subset_compl_iff_disjoint_left.mp sub⟩
  have high (X) (hx : X ∈ D) :
      2 * (H.filter fun Y => Disjoint X Y).card ≤ m + if X ∈ E then m else 0 := by
    have sz : Xᶜ.card = 2*r-1 := by
      rw [card_compl, Fintype.card_fin, in_layer.mp (mem_sdiff.mp hx).1]; omega
    have sub : (H.filter fun Y => Disjoint X Y) ⊆ Xᶜ.powersetCard (r-1) := by
      intro Y hy
      obtain ⟨u,v⟩ := mem_filter.mp hy
      exact mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_left.mpr v, uh _ u⟩
    split
    · have h := card_le_card sub
      rw [card_powersetCard, sz] at h
      unfold m
      omega
    next off =>
      rw [add_zero, show m = Xᶜ.card.choose (r-1) by rw [sz]]
      exact half_intersecting (by omega) sub fun Y y Z z =>
        cover _ hx off _ (mem_filter.mp y).1 _ (mem_filter.mp z).1
          (mem_filter.mp y).2 (mem_filter.mp z).2
  have total : 2 * H.card * m ≤ (D.card + E.card) * m := by
    have h := sum_le_sum high
    rw [← mul_sum, swap_count, sum_add_distrib, sum_ite_mem, sum_const_nat (fun _ _ => rfl : ∀ _ ∈ D, m = m),
      sum_const_nat (fun _ _ => rfl : ∀ _ ∈ D ∩ E, m = m)] at h
    have lower := sum_le_sum low
    rw [sum_const_nat (fun _ _ => rfl : ∀ _ ∈ H, m = m)] at lower
    rw [mul_assoc, add_mul]
    exact (Nat.mul_le_mul_left 2 lower).trans (h.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card inter_subset_right)) _))
  have le := Nat.le_of_mul_le_mul_right total (Nat.choose_pos (by omega))
  have eq : D.card + G.card = q.choose r := by
    rw [← layer_size, ← card_sdiff_add_card_eq_card
      (show G ⊆ layer q r from fun X hx => in_layer.mpr (ug X hx))]
  omega

private lemma price (hr : 2 ≤ r) (pop : q = 3*r-1) :
    (q-2).choose r ≤ 2 * star q 2 (r-1) := by
  let d := r-2
  let m := q-2
  have eq : r = d+2 := by omega
  have e : star q 2 (r-1) = m.choose d + (m+1).choose d := by
    have h := star_split q 2 (d+1)
    rw [show (q-2).choose (d+1) = m.choose (d+1) from rfl,
      show q.choose (d+1) = (m+1+1).choose (d+1) by rw [show m+1+1 = q by omega],
      Nat.choose_succ_succ', Nat.choose_succ_succ'] at h
    rw [show r-1 = d+1 by omega]
    omega
  have first := Nat.choose_succ_right_eq m d
  rw [show m-d = 2*d+3 by omega] at first
  have second := Nat.choose_succ_right_eq m (d+1)
  rw [show m-(d+1) = 2*(d+1) by omega] at second
  rw [e, eq]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d+2 by omega)
  linarith only [second, first, Nat.mul_le_mul_right (d+2)
    (Nat.choose_le_choose d (Nat.le_succ m)), Nat.zero_le (m.choose d)]

/-- Intersecting lower families satisfy the full chord in all ranks,
even without insertion or shifting. -/
theorem chord_intersecting (hr : 2 ≤ r) (pop : q = 3*r-1)
    (ug : ∀ X ∈ G, X.card = r) (uh : ∀ Y ∈ H, Y.card = r-1)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (inter : ∀ Y ∈ H, ∀ Z ∈ H, ¬Disjoint Y Z) :
    G.card * star q 2 (r-1) + H.card * (q-2).choose r ≤ q.choose r * star q 2 (r-1) := by
  have cap := guard_incidence hr pop ug uh guard ∅
    (fun _ _ _ Y y Z z _ _ => inter Y y Z z)
  rw [card_empty, add_zero] at cap
  linarith only [Nat.mul_le_mul_right (star q 2 (r-1)) cap, Nat.mul_le_mul_left H.card (price hr pop)]

end Twin

/-- It suffices to prove LS on this interior range. Neither endpoint
needs strict slack in any disjoint-link inequality. -/
theorem ls_three_of_interior {r : ℕ} (hr : 2 ≤ r)
    (test : let q := 3*r-1
      ∀ G H : Family q, IsLeftShifted G → (∀ X ∈ G, X.card = r) →
        (∀ Y ∈ H, Y.card = r-1) → Completes G H →
        (∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2) →
        star q 2 r < G.card →
        2 * G.card + (2*r).choose r ≤ 2 * q.choose r →
        (2*r).choose r * star q 2 (r-1) < 2 * H.card * (q-2).choose r →
        G.card * star q 2 (r-1) + H.card * (q-2).choose r ≤ q.choose r * star q 2 (r-1)) :
    LSStatement 3 r := by
  apply (ls_iff_pairs 3 r).mpr
  intro q s G H sh ug uh ins guard
  have pop : q = 3*r-1 := rfl
  by_cases small : G.card ≤ star q 2 r
  · have hh : H.card ≤ star q 2 (r-1) := by
      have sz : (r-1)+1 ≤ q-2 := by omega
      have unif : ∀ X ∈ G, X.card = (r-1)+1 := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using ug
      have bd := link_chord (c := 0) (p := 1) sz (by decide) (by decide) unif uh ins
        (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using small)
      simpa using bd
    change G.card * star q 2 (r-1) + H.card * (q-2).choose r ≤ q.choose r * star q 2 (r-1)
    rw [← star_split q 2 r, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ small)
      ((Nat.mul_le_mul_right _ hh).trans_eq (Nat.mul_comm _ _))
  by_cases active : H.Nonempty
  · have miss := guard_missing (by omega) pop ug uh guard active
    by_cases large : (2*r).choose r * star q 2 (r-1) < 2 * H.card * (q-2).choose r
    · exact test G H sh ug uh ins guard (lt_of_not_ge small) miss large
    change G.card * star q 2 (r-1) + H.card * (q-2).choose r ≤ q.choose r * star q 2 (r-1)
    linarith only [Nat.mul_le_mul_right (star q 2 (r-1)) miss, le_of_not_gt large]
  have sub : G ⊆ layer q r := fun X m => in_layer.mpr (ug X m)
  have cap := card_le_card sub
  rw [layer_size] at cap
  rw [not_nonempty_iff_eq_empty.mp active, card_empty, zero_mul, add_zero]
  exact Nat.mul_le_mul_right _ cap

/-- The diagonal at rank two leaves no interior range. -/
theorem ls_three_two : LSStatement 3 2 := by
  apply ls_three_of_interior (by decide)
  intro q G H _ _ _ _ _ above cap
  have a : 7 < G.card := above
  have b : 2 * G.card + 6 ≤ 2 * 10 := cap
  omega

theorem ls_three_one : LSStatement 3 1 := by simp [LSStatement, Twin.star]

end Erdos1020

end FileK3Chord

/- Erdos1020General/LS3HallDual.lean -/
section FileLS3HallDual
/-!
# Hall / Bipartite Double-Cover and EKR-Forced Duality for LS(3, r)

Three unconditional, all-rank (pure-kernel, no-shifting-required) structural results
for the cover-cost / LP-duality formulation of `LS(3, r)` on `Q = [3r - 1]`:

1. `bipartite_matching_cover_bound`: Any valid matching `M` in the bipartite double
   cover of the forbidden-pair graph `G_H` unconditionally lower-bounds twice the
   missing count `|layer (3r-1) r \ G|`. This formally validates every matching-pruned
   leaf of the fractional `LS(3, r)` branch-and-bound certificates (`r = 3, 4, 5`).
2. `ekr_of_twinEndBridge` & `ekr_subset`: Pure 2-matching `LS(2, r)` plus
   `twinEndBridge` yields exact Erdős–Ko–Rado (`|F| ≤ (n - 1).choose (m - 1)` for
   `2m ≤ n`) with zero external dependencies.
3. `ekr_forced_dual_bound` & `intersecting_ekr_sharpened`: Partitioning `layer q r`
   into upper shadow `S = ∂⁺H`, forced vertices `F = N_{G_H}(S)`, and remainder `R`,
   every vertex in `F` is missing and every vertex in `R` has intersecting link
   `H|_{Q \ B}` of size at most `(2r - 2).choose (r - 2)` by EKR, giving the explicit
   all-`r` fractional dual lower bound
     `2 * (2r - 2).choose (r - 2) * |F| + |remEdges| ≤ 2 * (2r - 2).choose (r - 2) * |missing|`.
   For intersecting `H`, this sharpens `K3Chord.guard_incidence` from `2|H| ≤ |missing|`
   to `(2r - 1)|H| ≤ (r - 1)|missing|`.
-/

namespace Erdos1020.LS3Hall
open Finset Twin

/-! ## 1. Bipartite double-cover matching lower bound (all r ≥ 1) -/

/-- A matching in the bipartite double cover of the Kneser-colored graph `G_H`:
each ordered pair `(B, C) ∈ M` consists of disjoint `r`-sets whose complement
lies in `H`, with distinct left endpoints and distinct right endpoints. -/
def IsDoubleCoverMatching {q : ℕ} (r : ℕ) (H : Family q)
    (M : Finset (Finset (Fin q) × Finset (Fin q))) : Prop :=
  (∀ e ∈ M, e.1.card = r ∧ e.2.card = r ∧ Disjoint e.1 e.2 ∧ (e.1 ∪ e.2)ᶜ ∈ H) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- Every matching in the bipartite double cover of `G_H` satisfies
`|M| ≤ 2 * |layer q r \ G|`. No shifting or insertion assumption is required. -/
theorem bipartite_matching_cover_bound {q r : ℕ} (hr : 1 ≤ r)
    {G H : Family q}
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    {M : Finset (Finset (Fin q) × Finset (Fin q))}
    (hM : IsDoubleCoverMatching r H M) :
    M.card ≤ 2 * (layer q r \ G).card := by
  classical
  obtain ⟨hEdge, hInjL, hInjR⟩ := hM
  let D := layer q r \ G
  let ML := M.filter fun e => e.1 ∉ G
  let MR := M.filter fun e => e.2 ∉ G
  have hCover : M ⊆ ML ∪ MR := by
    intro e he
    by_cases h1 : e.1 ∉ G
    · exact mem_union_left _ (mem_filter.mpr ⟨he, h1⟩)
    · push Not at h1
      by_cases h2 : e.2 ∉ G
      · exact mem_union_right _ (mem_filter.mpr ⟨he, h2⟩)
      · push Not at h2
        obtain ⟨c1, _, disj, memH⟩ := hEdge e he
        have ne12 : e.1 ≠ e.2 := disj.ne (card_pos.mp (c1.symm ▸ hr : 0 < e.1.card)).ne_empty
        have d1 : Disjoint e.1 (e.1 ∪ e.2)ᶜ :=
          disjoint_compl_right.mono_right (compl_le_compl subset_union_left)
        have d2 : Disjoint e.2 (e.1 ∪ e.2)ᶜ :=
          disjoint_compl_right.mono_right (compl_le_compl subset_union_right)
        exact (guard _ memH (outside_pair h1 h2 ne12 disj d1 d2)).elim
  have hL : ML.card ≤ D.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      obtain ⟨hm, notG⟩ := mem_filter.mp he
      exact mem_sdiff.mpr ⟨in_layer.mpr (hEdge e hm).1, notG⟩
    · intro e₁ h1 e₂ h2 eq
      exact hInjL e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 eq
  have hR : MR.card ≤ D.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨hm, notG⟩ := mem_filter.mp he
      exact mem_sdiff.mpr ⟨in_layer.mpr (hEdge e hm).2.1, notG⟩
    · intro e₁ h1 e₂ h2 eq
      exact hInjR e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 eq
  have hSub := (card_le_card hCover).trans (card_union_le ML MR)
  change M.card ≤ 2 * D.card
  omega

/-! ## 2. Exact Erdős–Ko–Rado via `LS(2, r)` + `twinEndBridge` -/

private lemma choose_two_eq (r : ℕ) (hr : 1 ≤ r) :
    (2 * r - 2).choose r = Twin.star (2 * r - 1) 1 (r - 1) := by
  cases r with
  | zero => omega
  | succ d =>
    cases d with
    | zero => decide
    | succ e =>
      have h1 : Twin.star (2 * (e + 2) - 1) 1 (e + 2 - 1) = (2 * (e + 2) - 2).choose e := by
        unfold Twin.star
        have eq1 : 2 * (e + 2) - 1 = (2 * e + 2) + 1 := by omega
        have eq2 : 2 * (e + 2) - 2 = 2 * e + 2 := by omega
        rw [eq1, show 2 * e + 2 + 1 - 1 = 2 * e + 2 by omega,
          show e + 2 - 1 = e + 1 by omega, Nat.choose_succ_succ', eq2]
        omega
      rw [h1]
      have hs := Nat.choose_symm (show e + 2 ≤ 2 * (e + 2) - 2 by omega)
      have eq : 2 * (e + 2) - 2 - (e + 2) = e := by omega
      rw [eq] at hs
      exact hs.symm

/-- `LS(2, r)` is immediate: every `Y ∈ H` forbids its unique complement `Yᶜ` from `G`. -/
theorem ls_two (r : ℕ) (hr : 1 ≤ r) : LSStatement 2 r := by
  cases r with
  | zero => omega
  | succ d =>
    apply (ls_iff_pairs 2 (d + 1)).mpr
    intro q s G H _ ug uh _ guard
    have hq : q = 2 * (d + 1) - 1 := rfl
    have hs : s = 1 := rfl
    have map_card : H.card ≤ (layer q (d + 1) \ G).card := by
      apply card_le_card_of_injOn (fun Y => Yᶜ)
      · intro Y hY
        have cy : Yᶜ.card = d + 1 := by
          rw [card_compl, Fintype.card_fin, uh Y hY, hq]; omega
        refine mem_sdiff.mpr ⟨in_layer.mpr cy, fun hmem => ?_⟩
        apply guard Y hY
        refine ⟨{Yᶜ}, ?_, by simp [hs], by simp⟩
        rw [singleton_subset_iff]
        exact mem_filter.mpr ⟨hmem, disjoint_compl_left⟩
      · intro Y₁ _ Y₂ _ eq
        exact compl_injective eq
    have split : (layer q (d + 1) \ G).card + G.card = q.choose (d + 1) := by
      rw [← layer_size, card_sdiff_add_card_eq_card (fun X hX => in_layer.mpr (ug X hX))]
    have hcoef : (q - s).choose (d + 1) = Twin.star q s d := by
      have eq1 : q - s = 2 * (d + 1) - 2 := by omega
      rw [eq1]
      simpa [hq, hs] using choose_two_eq (d + 1) (by omega)
    rw [hcoef]
    have hle : G.card + H.card ≤ q.choose (d + 1) := by omega
    simpa [Nat.add_mul] using Nat.mul_le_mul_right (Twin.star q s d) hle

/-- Exact Erdős–Ko–Rado on `Fin n` for `1 ≤ m` and `2m ≤ n`, proved from `ls_two`
and `twinEndBridge`. -/
theorem ekr_fin {n m : ℕ} (hm : 1 ≤ m) (hnm : 2 * m ≤ n)
    {F : Family n} (u : ∀ A ∈ F, A.card = m)
    (inter : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B) :
    F.card ≤ (n - 1).choose (m - 1) := by
  have emc : f n m 2 = emcBound n m 2 := twinEndBridge (by omega) hm (ls_two m hm) n (by omega)
  have no2 : ¬ F.HasHypergraphMatching 2 := by
    rintro ⟨M, sub, card2, pair⟩
    obtain ⟨A, B, ne, rfl⟩ := card_eq_two.mp card2
    have hA : A ∈ F := sub (mem_insert_self _ _)
    have hB : B ∈ F := sub (mem_insert_of_mem (mem_singleton_self _))
    exact inter A hA B hB (pair (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) ne)
  have hle : F.card ≤ f n m 2 := by
    let : DecidablePred (fun A : Family n => ¬ A.HasHypergraphMatching 2) :=
      fun _ => Classical.propDecidable _
    unfold f Hypergraph.extremalNumber
    apply le_sup
    exact mem_filter.mpr ⟨mem_powerset.mpr fun A hA => in_layer.mpr (u A hA), no2⟩
  rw [emc] at hle
  unfold emcBound at hle
  have hstar : n.choose m - (n - 2 + 1).choose m = (n - 1).choose (m - 1) := by
    cases n with
    | zero => omega
    | succ n' =>
      cases m with
      | zero => omega
      | succ m' =>
        rw [show n' + 1 - 2 + 1 = n' by omega, show n' + 1 - 1 = n' by omega,
          show m' + 1 - 1 = m' by omega, Nat.choose_succ_succ', Nat.add_sub_cancel]
  have hclq : (m * 2 - 1).choose m ≤ (n - 1).choose (m - 1) := by
    have hsym : (2 * m - 1).choose m = (2 * m - 1).choose (m - 1) := by
      have s := Nat.choose_symm (show m ≤ 2 * m - 1 by omega)
      rw [show 2 * m - 1 - m = m - 1 by omega] at s
      exact s.symm
    rw [Nat.mul_comm, hsym]
    exact Nat.choose_le_choose (m - 1) (by omega)
  rw [hstar] at hle
  exact hle.trans (max_le hclq le_rfl)

/-- Exact Erdős–Ko–Rado on an arbitrary subset `S : Finset (Fin q)` with `2m ≤ S.card`. -/
theorem ekr_subset {q m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin q)} (hS : 2 * m ≤ S.card)
    {F : Family q} (sub : F ⊆ S.powersetCard m)
    (inter : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B) :
    F.card ≤ (S.card - 1).choose (m - 1) := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let lift : Finset (Fin q) → Finset (Fin S.card) :=
    fun A => A.attach.filterMap (fun x => if h : x.1 ∈ S then some (e ⟨x.1, h⟩) else none)
      (by
        intro a b c ha hb
        split_ifs at ha hb with h1 h2
        · simp only [Option.mem_def, Option.some.injEq] at ha hb
          have heq := e.injective (ha.trans hb.symm)
          exact Subtype.ext (congrArg (fun x : S => x.1) heq)
        · simp at hb
        · simp at ha
        · simp at ha)
  let F' : Family S.card := F.image lift
  have hmem_lift : ∀ {A : Finset (Fin q)}, A ⊆ S →
      ∀ y : Fin S.card, y ∈ lift A ↔ (e.symm y).1 ∈ A := by
    intro A hAS y
    simp only [lift, mem_filterMap, mem_attach, true_and]
    constructor
    · rintro ⟨⟨x, hxA⟩, h⟩
      split_ifs at h with hxS
      · have hy := Option.some.inj h
        subst hy
        simpa using hxA
    · intro hyA
      refine ⟨⟨(e.symm y).1, hyA⟩, ?_⟩
      simp [(e.symm y).2]
  have hcard_lift : ∀ A ∈ F, (lift A).card = m := by
    intro A hA
    obtain ⟨hAS, hAc⟩ := mem_powersetCard.mp (sub hA)
    have hbij : (lift A).card = A.card := by
      refine Finset.card_bij (fun y _ => (e.symm y).1) ?_ ?_ ?_
      · intro y hy; exact (hmem_lift hAS y).mp hy
      · intro y₁ _ y₂ _ eq; exact e.symm.injective (Subtype.ext eq)
      · intro x hx
        exact ⟨e ⟨x, hAS hx⟩, (hmem_lift hAS _).mpr (by simpa using hx), by simp⟩
    exact hbij.trans hAc
  have hinj : Set.InjOn lift F := by
    intro A hA B hB eq
    have hAS := (mem_powersetCard.mp (sub hA)).1
    have hBS := (mem_powersetCard.mp (sub hB)).1
    ext x
    by_cases hxS : x ∈ S
    · have h1 := hmem_lift hAS (e ⟨x, hxS⟩)
      have h2 := hmem_lift hBS (e ⟨x, hxS⟩)
      simp only [Equiv.symm_apply_apply] at h1 h2
      rw [← h1, eq, h2]
    · exact ⟨fun h => (hxS (hAS h)).elim, fun h => (hxS (hBS h)).elim⟩
  have hcard_eq : F'.card = F.card := card_image_of_injOn hinj
  rw [← hcard_eq]
  apply ekr_fin hm hS
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    exact hcard_lift A hA
  · intro A' hA' B' hB' hdisj
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    have hAS := (mem_powersetCard.mp (sub hA)).1
    have hBS := (mem_powersetCard.mp (sub hB)).1
    apply inter A hA B hB
    rw [disjoint_left]
    intro x hxA hxB
    have yA : e ⟨x, hAS hxA⟩ ∈ lift A := (hmem_lift hAS _).mpr (by simpa using hxA)
    have yB : e ⟨x, hAS hxA⟩ ∈ lift B := (hmem_lift hBS _).mpr (by simpa using hxB)
    exact disjoint_left.mp hdisj yA yB

/-! ## 3. Explicit All-Rank EKR-Forced Fractional Dual for `LS(3, r)` -/

/-- Upper shadow `∂⁺H` on layer `r`. -/
noncomputable def upperShadow {q : ℕ} (r : ℕ) (H : Family q) : Family q := by
  classical
  exact (layer q r).filter fun B => ∃ Y ∈ H, Y ⊆ B

/-- Forced missing vertices `F(H) = {B ∈ layer q r : ν(H|_{Q \ B}) ≥ 2}`. -/
noncomputable def forcedSet {q : ℕ} (r : ℕ) (H : Family q) : Family q := by
  classical
  exact (layer q r).filter fun B =>
    ∃ Y ∈ H, ∃ Z ∈ H, Disjoint Y Z ∧ Disjoint B Y ∧ Disjoint B Z

/-- Remaining vertices `R(H) = (layer q r \ ∂⁺H) \ F(H)`. -/
noncomputable def remSet {q : ℕ} (r : ℕ) (H : Family q) : Family q := by
  classical
  exact (layer q r \ upperShadow r H) \ forcedSet r H

/-- Ordered forbidden pairs inside `R(H)`: `{(B, C) ∈ R × R : B ∩ C = ∅, (B ∪ C)ᶜ ∈ H}`. -/
noncomputable def remEdges {q : ℕ} (r : ℕ) (H : Family q) :
    Finset (Finset (Fin q) × Finset (Fin q)) := by
  classical
  exact ((remSet r H).product (remSet r H)).filter fun p =>
    Disjoint p.1 p.2 ∧ (p.1 ∪ p.2)ᶜ ∈ H

private lemma guard_forced_miss {q r : ℕ} (hr : 2 ≤ r) (pop : q = 3 * r - 1)
    {G H : Family q} (uh : ∀ Y ∈ H, Y.card = r - 1)
    (ins : Completes G H)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2) :
    forcedSet r H ⊆ layer q r \ G := by
  classical
  intro B hB
  obtain ⟨hBL, Y, hY, Z, hZ, dYZ, dBY, dBZ⟩ := mem_filter.mp hB
  refine mem_sdiff.mpr ⟨hBL, fun hBG => ?_⟩
  have hcap : (B ∪ Y ∪ Z).card < q := by
    have c1 := (card_union_le (B ∪ Y) Z).trans (Nat.add_le_add_right (card_union_le B Y) Z.card)
    rw [in_layer.mp hBL, uh Y hY, uh Z hZ] at c1
    omega
  have hpos : 0 < (B ∪ Y ∪ Z)ᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  simp only [mem_compl, mem_union, not_or] at hx
  have dBZ' : Disjoint B (insert x Z) := disjoint_insert_right.mpr ⟨hx.1.1, dBZ⟩
  have neBZ' : B ≠ insert x Z :=
    dBZ'.ne (card_pos.mp (by rw [in_layer.mp hBL]; omega : 0 < B.card)).ne_empty
  have dZ'Y : Disjoint (insert x Z) Y := disjoint_insert_left.mpr ⟨hx.1.2, dYZ.symm⟩
  exact guard Y hY (outside_pair hBG (ins Z hZ x hx.2) neBZ' dBZ' dBY dZ'Y)

/-- **Unconditional All-Rank EKR-Forced Fractional Dual for `LS(3, r)`.**
For EVERY `r ≥ 2` and EVERY admissible `(G, H)` on `Q = [3r - 1]` (no shifting
needed!), with `k_r = (2r - 2).choose (r - 2)`:
  `2 * k_r * |F(H)| + |remEdges(H)| ≤ 2 * k_r * |layer q r \ G|`. -/
theorem ekr_forced_dual_bound {q r : ℕ} (hr : 2 ≤ r) (pop : q = 3 * r - 1)
    {G H : Family q} (uh : ∀ Y ∈ H, Y.card = r - 1)
    (ins : Completes G H)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2) :
    2 * (2 * r - 2).choose (r - 2) * (forcedSet r H).card + (remEdges r H).card ≤
      2 * (2 * r - 2).choose (r - 2) * (layer q r \ G).card := by
  classical
  let D := layer q r \ G
  let F := forcedSet r H
  let R := remSet r H
  let E := remEdges r H
  let kr := (2 * r - 2).choose (r - 2)
  have hF_sub : F ⊆ D := guard_forced_miss hr pop uh ins guard
  have hD_split : F.card + (D \ F).card = D.card := by
    rw [add_comm, card_sdiff_add_card_eq_card hF_sub]
  -- Every ordered edge (B, C) ∈ E has B ∉ G or C ∉ G, and B, C ∈ R ⊆ layer q r \ F.
  let EL := E.filter fun p => p.1 ∈ D \ F
  let ER := E.filter fun p => p.2 ∈ D \ F
  have hE_cover : E ⊆ EL ∪ ER := by
    intro p hp
    obtain ⟨hprod, hdisj, hmemH⟩ := mem_filter.mp hp
    obtain ⟨hp1R, hp2R⟩ := mem_product.mp hprod
    have hp1L : p.1 ∈ layer q r := (mem_sdiff.mp (mem_sdiff.mp hp1R).1).1
    have hp2L : p.2 ∈ layer q r := (mem_sdiff.mp (mem_sdiff.mp hp2R).1).1
    have hp1nF : p.1 ∉ F := (mem_sdiff.mp hp1R).2
    have hp2nF : p.2 ∉ F := (mem_sdiff.mp hp2R).2
    by_cases h1 : p.1 ∉ G
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp1L, h1⟩, hp1nF⟩⟩)
    · push Not at h1
      by_cases h2 : p.2 ∉ G
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp2L, h2⟩, hp2nF⟩⟩)
      · push Not at h2
        have ne12 : p.1 ≠ p.2 :=
          hdisj.ne (card_pos.mp (by rw [in_layer.mp hp1L]; omega : 0 < p.1.card)).ne_empty
        have d1 : Disjoint p.1 (p.1 ∪ p.2)ᶜ :=
          disjoint_compl_right.mono_right (compl_le_compl subset_union_left)
        have d2 : Disjoint p.2 (p.1 ∪ p.2)ᶜ :=
          disjoint_compl_right.mono_right (compl_le_compl subset_union_right)
        exact (guard _ hmemH (outside_pair h1 h2 ne12 hdisj d1 d2)).elim
  -- For any B ∈ R, the fiber {p ∈ E : p.1 = B} injects into H|_{Bᶜ}, which is intersecting on
  -- Bᶜ (card 2r - 1), hence has size ≤ kr = (2r - 2).choose (r - 2) by EKR!
  have hdeg : ∀ B ∈ R, (E.filter fun p => p.1 = B).card ≤ kr := by
    intro B hBR
    have hBL : B ∈ layer q r := (mem_sdiff.mp (mem_sdiff.mp hBR).1).1
    have hBnF : B ∉ F := (mem_sdiff.mp hBR).2
    have hBc : Bᶜ.card = 2 * r - 1 := by
      rw [card_compl, Fintype.card_fin, in_layer.mp hBL, pop]; omega
    let HB := H.filter fun Y => Disjoint B Y
    have h_inj : (E.filter fun p => p.1 = B).card ≤ HB.card := by
      apply card_le_card_of_injOn (fun p => (p.1 ∪ p.2)ᶜ)
      · intro p hp
        obtain ⟨hpE, hp1⟩ := mem_filter.mp hp
        obtain ⟨_, _, hmemH⟩ := mem_filter.mp hpE
        refine mem_filter.mpr ⟨hmemH, ?_⟩
        rw [← hp1]
        exact disjoint_compl_right.mono_right (compl_le_compl subset_union_left)
      · intro p₁ h1 p₂ h2 eq
        obtain ⟨hp1E, rfl⟩ := mem_filter.mp h1
        obtain ⟨hp2E, hp2B⟩ := mem_filter.mp h2
        obtain ⟨_, hd1, _⟩ := mem_filter.mp hp1E
        obtain ⟨_, hd2, _⟩ := mem_filter.mp hp2E
        have hunion : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := compl_injective eq
        have h2eq : p₁.2 = p₂.2 := by
          rw [hp2B] at hunion hd2
          ext x
          constructor
          · intro hx
            have hmem : x ∈ p₁.1 ∪ p₂.2 := hunion ▸ mem_union_right _ hx
            rcases mem_union.mp hmem with h | h
            · exact (disjoint_left.mp hd1 h hx).elim
            · exact h
          · intro hx
            have hmem : x ∈ p₁.1 ∪ p₁.2 := hunion.symm ▸ mem_union_right _ hx
            rcases mem_union.mp hmem with h | h
            · exact (disjoint_left.mp hd2 h hx).elim
            · exact h
        exact Prod.ext hp2B.symm h2eq
    have hHB_sub : HB ⊆ Bᶜ.powersetCard (r - 1) := by
      intro Y hY
      obtain ⟨hYH, hdisj⟩ := mem_filter.mp hY
      exact mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_left.mpr hdisj, uh Y hYH⟩
    have hHB_inter : ∀ Y ∈ HB, ∀ Z ∈ HB, ¬ Disjoint Y Z := by
      intro Y hY Z hZ dYZ
      obtain ⟨hYH, dBY⟩ := mem_filter.mp hY
      obtain ⟨hZH, dBZ⟩ := mem_filter.mp hZ
      exact hBnF (mem_filter.mpr ⟨hBL, Y, hYH, Z, hZH, dYZ, dBY, dBZ⟩)
    have hekr := ekr_subset (m := r - 1) (by omega) (by rw [hBc]; omega) hHB_sub hHB_inter
    rw [hBc, show 2 * r - 1 - 1 = 2 * r - 2 by omega, show r - 1 - 1 = r - 2 by omega] at hekr
    exact h_inj.trans hekr
  -- Bound |EL| ≤ |D \ F| * kr via fiber decomposition over p.1
  have hEL_le : EL.card ≤ (D \ F).card * kr := by
    have hfib : EL.card = ∑ B ∈ D \ F, (EL.filter fun p => p.1 = B).card := by
      rw [← card_biUnion]
      · congr 1
        ext p
        simp only [mem_biUnion, mem_filter]
        exact ⟨fun h => ⟨p.1, (mem_filter.mp h).2, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro B₁ _ B₂ _ hne
        exact disjoint_left.mpr fun p h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hfib]
    calc
      ∑ B ∈ D \ F, (EL.filter fun p => p.1 = B).card
        ≤ ∑ _B ∈ D \ F, kr := by
            refine sum_le_sum fun B _ => ?_
            by_cases hBR : B ∈ R
            · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hdeg B hBR)
            · have hempty : (EL.filter fun p => p.1 = B) = ∅ := by
                ext p
                simp only [mem_filter, notMem_empty, iff_false, not_and]
                intro hpEL hp1
                have hp1R : p.1 ∈ R := (mem_product.mp (mem_filter.mp (mem_filter.mp hpEL).1).1).1
                exact hBR (hp1 ▸ hp1R)
              rw [hempty, card_empty]
              exact Nat.zero_le _
      _ = (D \ F).card * kr := by simp
  -- Symmetry: |ER| = |EL| via Prod.swap
  have hER_eq : ER.card = EL.card := by
    apply card_bij (fun p _ => p.swap)
    · intro p hp
      obtain ⟨hpE, hp2⟩ := mem_filter.mp hp
      obtain ⟨hprod, hdisj, hmemH⟩ := mem_filter.mp hpE
      obtain ⟨h1R, h2R⟩ := mem_product.mp hprod
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2R, h1R⟩, hdisj.symm, ?_⟩, hp2⟩
      simpa [union_comm] using hmemH
    · intro p₁ _ p₂ _ eq; exact Prod.swap_injective eq
    · intro p hp
      obtain ⟨hpE, hp1⟩ := mem_filter.mp hp
      obtain ⟨hprod, hdisj, hmemH⟩ := mem_filter.mp hpE
      obtain ⟨h1R, h2R⟩ := mem_product.mp hprod
      refine ⟨p.swap, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2R, h1R⟩, hdisj.symm, ?_⟩, hp1⟩, by simp⟩
      simpa [union_comm] using hmemH
  have hE_le : E.card ≤ 2 * kr * (D \ F).card := by
    have h1 := (card_le_card hE_cover).trans (card_union_le EL ER)
    rw [hER_eq] at h1
    nlinarith
  have hmul := Nat.mul_le_mul_left (2 * kr) hD_split.le
  linarith

/-- **Sharpened Intersecting Lower-Family Bound (all `r ≥ 2`, no shifting).**
When `H` is intersecting (`ν(H) ≤ 1`), every complementary pair of `Q \ Y` (`Y ∈ H`)
lies in `remEdges`, so `ekr_forced_dual_bound` immediately strengthens `K3Chord.guard_incidence`
from `2|H| ≤ |missing|` to `(2r - 1)|H| ≤ (r - 1)|missing|`. -/
theorem intersecting_ekr_sharpened {q r : ℕ} (hr : 2 ≤ r) (pop : q = 3 * r - 1)
    {G H : Family q} (uh : ∀ Y ∈ H, Y.card = r - 1)
    (ins : Completes G H)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (inter : ∀ Y ∈ H, ∀ Z ∈ H, ¬ Disjoint Y Z) :
    (2 * r - 1) * H.card ≤ (r - 1) * (layer q r \ G).card := by
  classical
  have hdual := ekr_forced_dual_bound hr pop uh ins guard
  have hF_empty : (forcedSet r H).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro B hB
    obtain ⟨_, Y, hY, Z, hZ, dYZ, _, _⟩ := mem_filter.mp hB
    exact inter Y hY Z hZ dYZ
  -- Every (Y, B) with Y ∈ H and B ⊆ Yᶜ, |B| = r gives an ordered edge (B, Yᶜ \ B) ∈ remEdges r H
  have hE_ge : H.card * (2 * r).choose r ≤ (remEdges r H).card := by
    let P := H.biUnion fun Y => (Yᶜ.powersetCard r).image fun B => (B, Yᶜ \ B)
    have hP_sub : P ⊆ remEdges r H := by
      intro p hp
      obtain ⟨Y, hY, hpY⟩ := mem_biUnion.mp hp
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hpY
      obtain ⟨hBYc, hBc⟩ := mem_powersetCard.mp hB
      have hYc_card : Yᶜ.card = 2 * r := by
        rw [card_compl, Fintype.card_fin, uh Y hY, pop]; omega
      have hCc : (Yᶜ \ B).card = r := by rw [card_sdiff_of_subset hBYc, hYc_card, hBc]; omega
      have hdisj : Disjoint B (Yᶜ \ B) := disjoint_sdiff_self_right
      have hunion : (B ∪ (Yᶜ \ B))ᶜ = Y := by
        rw [union_sdiff_of_subset hBYc, compl_compl]
      have hnotS : ∀ X : Finset (Fin q), X ⊆ Yᶜ → X ∉ upperShadow r H := by
        intro X hXY hXS
        obtain ⟨_, Z, hZH, hZX⟩ := mem_filter.mp hXS
        exact inter Y hY Z hZH (subset_compl_iff_disjoint_left.mp (hZX.trans hXY))
      have hnotF : ∀ X : Finset (Fin q), X ∉ forcedSet r H := by
        intro X hXF
        obtain ⟨_, A₁, hA₁, A₂, hA₂, dA, _, _⟩ := mem_filter.mp hXF
        exact inter A₁ hA₁ A₂ hA₂ dA
      have hBR : B ∈ remSet r H :=
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨in_layer.mpr hBc, hnotS B hBYc⟩, hnotF B⟩
      have hCR : Yᶜ \ B ∈ remSet r H :=
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨in_layer.mpr hCc, hnotS _ sdiff_subset⟩, hnotF _⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hBR, hCR⟩, hdisj, by dsimp; rwa [hunion]⟩
    have hP_card : P.card = H.card * (2 * r).choose r := by
      rw [card_biUnion]
      · trans ∑ _Y ∈ H, (2 * r).choose r
        · refine sum_congr rfl fun Y hY => ?_
          rw [card_image_of_injOn (fun B₁ _ B₂ _ eq => congrArg Prod.fst eq),
            card_powersetCard, card_compl, Fintype.card_fin, uh Y hY, pop]
          congr 1; omega
        · simp
      · intro Y₁ hY₁ Y₂ hY₂ hne
        refine disjoint_left.mpr fun p hp1 hp2 => ?_
        obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hp1
        obtain ⟨B₂, hB₂, hpeq⟩ := mem_image.mp hp2
        have h1 : (B₁ ∪ (Y₁ᶜ \ B₁))ᶜ = Y₁ := by
          rw [union_sdiff_of_subset (mem_powersetCard.mp hB₁).1, compl_compl]
        have h2 : (B₂ ∪ (Y₂ᶜ \ B₂))ᶜ = Y₂ := by
          rw [union_sdiff_of_subset (mem_powersetCard.mp hB₂).1, compl_compl]
        have h3 : (B₁ ∪ (Y₁ᶜ \ B₁))ᶜ = (B₂ ∪ (Y₂ᶜ \ B₂))ᶜ := by
          have := congrArg (fun x : Finset (Fin q) × Finset (Fin q) => (x.1 ∪ x.2)ᶜ) hpeq
          exact this.symm
        exact hne (h1.symm.trans (h3.trans h2))
    exact hP_card ▸ card_le_card hP_sub
  -- Binomial identity: (r - 1) * (2r).choose r = 2 * (2r - 1) * (2r - 2).choose (r - 2)
  have hbinom : (r - 1) * (2 * r).choose r = 2 * (2 * r - 1) * (2 * r - 2).choose (r - 2) := by
    have step1 : (2 * r).choose r = 2 * (2 * r - 1).choose (r - 1) := by
      have s := Nat.choose_succ_succ (2 * r - 1) (r - 1)
      rw [show (2 * r - 1).succ = 2 * r by omega, show (r - 1).succ = r by omega] at s
      have sym := Nat.choose_symm (show r ≤ 2 * r - 1 by omega)
      rw [show 2 * r - 1 - r = r - 1 by omega] at sym
      omega
    have step2 : (r - 1) * (2 * r - 1).choose (r - 1) = (2 * r - 1) * (2 * r - 2).choose (r - 2) := by
      have s := Nat.add_one_mul_choose_eq (2 * r - 2) (r - 2)
      rw [show 2 * r - 2 + 1 = 2 * r - 1 by omega, show r - 2 + 1 = r - 1 by omega] at s
      linarith
    rw [step1]
    linarith
  rw [hF_empty, Nat.mul_zero, Nat.zero_add] at hdual
  have hcomb : H.card * (2 * r).choose r ≤ 2 * (2 * r - 2).choose (r - 2) * (layer q r \ G).card :=
    hE_ge.trans hdual
  have hkr_pos : 0 < 2 * (2 * r - 2).choose (r - 2) :=
    Nat.mul_pos (by decide) (Nat.choose_pos (by omega))
  apply Nat.le_of_mul_le_mul_left _ hkr_pos
  have hmul := Nat.mul_le_mul_left (r - 1) hcomb
  nlinarith [hbinom]

end Erdos1020.LS3Hall

end FileLS3HallDual

/- Erdos1020General/ChordInduction.lean -/
section FileChordInduction
/-! The exact scope of the three certificate arguments. The analytic
and computational inputs remain explicit hypotheses in this module. -/

namespace Erdos1020

structure ChordInputs : Prop where
  three (r : ℕ) (hr : 3 ≤ r) : LSStatement 3 r
  four (r : ℕ) (hr : 3 ≤ r) : LSStatement 4 r
  step (k r : ℕ) (hk : 5 ≤ k) (hr : 3 ≤ r) :
    LSStatement (k-1) r → LSStatement k (r-1) →
    LSStatement (k-1) (r-1) → LSStatement k r

namespace ChordInputs

/-- Once both fixed-row bounds and the single induction step have been
established, the smaller hypotheses only ever decrease the sum of indices. -/
theorem chord (ch : ChordInputs) (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) :
    LSStatement k r := by
  suffices general : ∀ d k r : ℕ, k + r ≤ d → 2 ≤ k → 2 ≤ r → LSStatement k r from
    general (k+r) k r le_rfl hk hr
  intro d
  induction d with
  | zero => intro k r h hk hr; omega
  | succ d ih =>
    intro k r h hk hr
    by_cases rank : r = 2
    · subst r
      exact ls_graph _ hk
    by_cases two : k = 2
    · subst k
      exact LS3Hall.ls_two _ (by omega)
    by_cases three : k = 3
    · subst k
      exact ch.three r (by omega)
    by_cases four : k = 4
    · subst k
      exact ch.four r (by omega)
    apply ch.step k r (by omega) (by omega)
    · apply ih <;> omega
    · apply ih <;> omega
    · apply ih <;> omega

theorem matching (ch : ChordInputs) (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    EMCStatement r k := by
  by_cases rank : r = 1
  · subst r
    exact emc_rank_one hk
  exact twinEndBridge hk hr (ch.chord k r hk (by omega))

theorem all_sizes (ch : ChordInputs) (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k := by
  split
  · exact f_of_lt_kr (by assumption)
  · exact ch.matching r k hr hk n (by rw [Nat.mul_comm]; omega)


end ChordInputs
end Erdos1020
end FileChordInduction

/- Erdos1020General/ChordCut.lean -/
section FileChordCut
namespace Erdos1020
open Finset Twin

/-- Two nested shifted lower families differ by one row. The weighted
score crosses the threshold between them, with the upper family fixed. -/
structure ChordCut (k r n : ℕ) where
  G : Family n
  H : Family n
  Y : Finset (Fin n)
  upper : IsLeftShifted G
  uniform : ∀ X ∈ G, X.card = r
  lower : IsLeftShifted H
  sub : H ⊆ eligible k r G
  mem : Y ∈ H
  trimmed : IsLeftShifted (H.erase Y)
  below : G.card * star n (k-1) (r-1) + (H.erase Y).card * (n-(k-1)).choose r ≤
    n.choose r * star n (k-1) (r-1)
  above : n.choose r * star n (k-1) (r-1) <
    G.card * star n (k-1) (r-1) + H.card * (n-(k-1)).choose r

def ChordExclusion : Prop :=
  ∀ k r : ℕ, 4 ≤ k → 3 ≤ r →
    LSStatement (k-1) r → LSStatement k (r-1) → LSStatement (k-1) (r-1) →
    IsEmpty (ChordCut k r (k*r-1))

namespace ChordCut
variable {k r n : ℕ}

private lemma remove_top {H : Family n} (sh : IsLeftShifted H) (ne : H.Nonempty) :
    ∃ Y ∈ H, IsLeftShifted (H.erase Y) := by
  -- Same largest-label-sum criterion as SliceExtremal, without external imports.
  obtain ⟨Y,hy,top⟩ := H.exists_max_image (fun a => ∑ i ∈ a, i.val) ne
  refine ⟨Y,hy,?_⟩
  intro i j ij X hx hj hi
  have mx := mem_of_mem_erase hx
  refine mem_erase.mpr ⟨?_, sh i j ij X mx hj hi⟩
  intro h
  have dec : (∑ z ∈ insert i (X.erase j), z.val) < ∑ z ∈ X, z.val := by
    rw [sum_insert (fun m => hi (mem_of_mem_erase m))]
    exact (Nat.add_lt_add_right (show i.val < j.val from ij) _).trans_eq
      (add_sum_erase X Fin.val hj)
  rw [h] at dec
  exact dec.not_ge (top X mx)

/-- Take a shifted violating lower family of least cardinality. -/
theorem of_failure (fail : ¬ LSStatement k r) : Nonempty (ChordCut k r (k*r-1)) := by
  classical
  dsimp only [LSStatement] at fail
  push Not at fail
  obtain ⟨G,sh,unif,large⟩ := fail
  let n := k*r-1
  let cost := star n (k-1) (r-1)
  let delta := (n-(k-1)).choose r
  let bad (H : Family n) := IsLeftShifted H ∧ H ⊆ eligible k r G ∧
     n.choose r * cost < G.card*cost + H.card*delta
  let L := univ.filter bad
  have initial : eligible k r G ∈ L :=
    mem_filter.mpr ⟨mem_univ _,eligible_shifted sh,Subset.rfl,large⟩
  obtain ⟨H,hH,small⟩ := L.exists_min_image card ⟨_,initial⟩
  obtain ⟨lower,sub,h⟩ := (mem_filter.mp hH).2
  have ne : H.Nonempty := by
    by_contra! empty
    have le : G.card ≤ n.choose r := by
      rw [← layer_size]
      exact card_le_card fun _ h => in_layer.mpr (unif _ h)
    simp only [empty,card_empty,zero_mul,add_zero] at h
    exact h.not_ge (Nat.mul_le_mul_right _ le)
  obtain ⟨Y,hy,shifted⟩ := remove_top lower ne
  refine ⟨G,H,Y,sh,unif,lower,sub,hy,shifted,?_,h⟩
  by_contra! too_large
  exact (card_erase_lt_of_mem hy).not_ge (small _ (mem_filter.mpr
    ⟨mem_univ _,shifted,(erase_subset Y H).trans sub,too_large⟩))

theorem excludes (c : ChordCut k r (k*r-1)) : ¬ LSStatement k r := by
  intro ok
  have bound := ok c.G c.upper c.uniform
  exact c.above.not_ge (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (card_le_card c.sub)) _) bound)

theorem iff_empty : LSStatement k r ↔ IsEmpty (ChordCut k r (k*r-1)) := by
  constructor
  · exact fun h => ⟨fun c => c.excludes h⟩
  intro he
  by_contra h
  exact (of_failure h).elim he.false

variable (c : ChordCut k r n)

def gap : ℕ := n.choose r * star n (k-1) (r-1) -
  (c.G.card * star n (k-1) (r-1) + (c.H.erase c.Y).card * (n-(k-1)).choose r)

theorem gap_lt : c.gap < (n-(k-1)).choose r := by
  have h := c.above
  rw [← card_erase_add_one c.mem, Nat.succ_mul] at h
  unfold gap
  have t := c.below
  omega

def theta : ℚ := c.gap / ((n-(k-1)).choose r : ℚ)

include c in
theorem slope_pos : (0 : ℚ) < (n-(k-1)).choose r := by
  have h := lt_of_le_of_lt (Nat.zero_le _) c.gap_lt
  exact_mod_cast h

theorem theta_bounds : 0 ≤ c.theta ∧ c.theta < 1 := by
  constructor
  · exact div_nonneg (by positivity) c.slope_pos.le
  · exact (div_lt_one c.slope_pos).mpr (by exact_mod_cast c.gap_lt)

/-- The upper layer is Boolean. Just one lower row is allowed fractional weight. -/
def weight (X : Finset (Fin n)) : ℚ :=
  if X ∈ c.H.erase c.Y then 1 else if X = c.Y then c.theta else 0

theorem at_row : c.weight c.Y = c.theta := by simp [weight]

theorem below_row {X : Finset (Fin n)} (hx : X ∈ c.H.erase c.Y) : c.weight X = 1 :=
  ite_eq_left hx

theorem supported {X : Finset (Fin n)} (hx : 0 < c.weight X) : X ∈ c.H := by
  unfold weight at hx
  split_ifs at hx with h g
  · exact mem_of_mem_erase h
  · exact g.symm ▸ c.mem
  · exact (lt_irrefl _ hx).elim

theorem strict_predecessor {X : Finset (Fin n)} (hx : 0 < c.weight X)
    {i j : Fin n} (lt : i < j) (hj : j ∈ X) (hi : i ∉ X) :
    c.weight (insert i (X.erase j)) = 1 := by
  apply c.below_row
  have h := c.supported hx
  by_cases e : X = c.Y
  · refine mem_erase.mpr ⟨?_,c.lower i j lt _ h hj hi⟩
    rw [← e]
    exact fun eq => hi (eq ▸ (mem_insert_self i (X.erase j)))
  exact c.trimmed i j lt X (mem_erase.mpr ⟨e,h⟩) hj hi

theorem thresholds {u : ℚ} (hu : 0 < u) (one : u ≤ 1) (X : Finset (Fin n)) :
    u ≤ c.weight X ↔ X ∈ (if u ≤ c.theta then c.H else c.H.erase c.Y) := by
  by_cases he : X = c.Y
  · rw [he,c.at_row]
    split <;> simp_all [c.mem]
  by_cases m : X ∈ c.H
  · have off := mem_erase.mpr ⟨he,m⟩
    rw [c.below_row off]
    split <;> simp [m,off,one]
  split <;> simp [weight,he,m,hu.not_ge]

theorem balanced :
    (c.G.card : ℚ) * star n (k-1) (r-1) +
    ((c.H.erase c.Y).card + c.theta) * (n-(k-1)).choose r =
    (n.choose r : ℚ) * star n (k-1) (r-1) := by
  have h := Nat.add_sub_of_le c.below
  rw [add_mul,theta,div_mul_cancel₀ _ c.slope_pos.ne',← add_assoc]
  change c.G.card * star n (k-1) (r-1) + (c.H.erase c.Y).card *
    (n-(k-1)).choose r + c.gap = n.choose r * star n (k-1) (r-1) at h
  exact_mod_cast h


end ChordCut
end Erdos1020
end FileChordCut

/- Erdos1020General/ChordMass.lean -/
section FileChordMass
/-! The two density restrictions follow directly from the shadow chord.
Off a row, the same statement applies at the smaller parameters. -/

namespace Erdos1020
open Finset Twin
variable {k r n : ℕ} {G H : Family n}

namespace ChordCut

lemma room (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    r ≤ n-(k-1) := by
  have : k+r ≤ k*r := by nlinarith
  omega

lemma to_star (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1)
    (ug : ∀ X ∈ G, X.card = r) (sub : H ⊆ eligible k r G)
    (small : G.card ≤ star n (k-1) r) :
    H.card ≤ star n (k-1) (r-1) := by
  classical
  have rank : r-1+1 = r := by omega
  have v : ∀ Y ∈ H, Y.card = r-1 := fun _ h => in_layer.mp (mem_filter.mp (sub h)).1
  have complete : Completes G H := fun _ h => (mem_filter.mp (sub h)).2.1
  have h := link_chord (n := n) (s := k-1) (d := r-1) (c := 0) (p := 1)
    (by rw [rank]; exact room hk hr pop) (by omega) (by decide)
    (by rw [rank]; exact ug) v complete (by simpa only [zero_add,one_mul,rank] using small)
  simpa only [zero_add,one_mul] using h

/-- Under the two-layer inequality the lower layer never exceeds its
star size. This needs no separate comparison with a smaller clique. -/
theorem lower_bound (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1)
    (ls : LSStatement k r) (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = r)
    (sub : H ⊆ eligible k r G) :
    H.card ≤ star n (k-1) (r-1) := by
  by_cases small : G.card ≤ star n (k-1) r
  · exact to_star hk hr pop ug sub small
  have big := le_of_not_ge small
  have pos := Nat.choose_pos (room hk hr pop)
  subst n
  apply Nat.le_of_mul_le_mul_right _ pos
  have h := ls G sh ug
  have lower := Nat.mul_le_mul_right ((k*r-1-(k-1)).choose r) (card_le_card sub)
  have upper := Nat.mul_le_mul_right (star (k*r-1) (k-1) (r-1)) big
  have split := star_split (k*r-1) (k-1) r
  have a := congrArg (· * star (k*r-1) (k-1) (r-1)) split
  rw [Nat.add_mul] at a
  rw [Nat.mul_comm (star (k*r-1) (k-1) (r-1))]
  omega

variable (c : ChordCut k r n)

theorem upper_excess (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    star n (k-1) r < c.G.card := by
  by_contra! h
  have a := to_star hk hr pop c.uniform c.sub h
  apply c.above.not_ge
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ a)) ?_
  rw [Nat.mul_comm (star n (k-1) (r-1)),← Nat.add_mul,star_split]

theorem mass :
    ∑ Y ∈ layer n (r-1), c.weight Y = ((c.H.erase c.Y).card : ℚ) + c.theta := by
  classical
  have sub : c.H ⊆ layer n (r-1) := fun _ h => (mem_filter.mp (c.sub h)).1
  rw [← sum_subset sub (fun Y _ m => by
    have ne : Y ≠ c.Y := fun e => m (e.symm ▸ c.mem)
    simp [weight,ne,m]), ← add_sum_erase _ _ c.mem,at_row,add_comm]
  congr 1
  rw [sum_congr rfl (fun X h => c.below_row h)]
  simp

/-- D, E in Equation (1.2) before the final normalization. -/
def avoidance (n k j : ℕ) : ℚ := ((n-(k-1)).choose j : ℚ) / n.choose j

def g : ℚ := (c.G.card : ℚ)/n.choose r

def h : ℚ := (∑ Y ∈ layer n (r-1), c.weight Y) / (n.choose (r-1) : ℚ)

theorem affine (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    (1-avoidance n k (r-1))*c.g+avoidance n k r*c.h = 1-avoidance n k (r-1) := by
  have nr : r ≤ n := (room hk hr pop).trans (Nat.sub_le _ _)
  have u : (0 : ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos nr
  have l : (0 : ℚ) < n.choose (r-1) := by exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
  have eq := c.balanced
  unfold Twin.star at eq
  rw [Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _))] at eq
  unfold g h avoidance
  rw [mass]
  field_simp
  linarith only [eq]


end ChordCut
end Erdos1020
end FileChordMass

/- Erdos1020General/ChordRows.lean -/
section FileChordRows
/-! Ordered restrictions to the complement of a row. The original upper
restriction from SliceRows is shared with the conditional bounds. -/

namespace Erdos1020.Slice
open Finset Twin
variable {n q k r : ℕ} {G H : Family n} {X : Finset (Fin n)}

def restrict (e : Fin q ↪o Fin n) (F : Family n) : Family q :=
  univ.filter fun A => A.map e.toEmbedding ∈ F

lemma mem_restrict {e : Fin q ↪o Fin n} {A : Finset (Fin q)} :
    A ∈ restrict e G ↔ A.map e.toEmbedding ∈ G := by simp [restrict]

lemma restrict_card {e : Fin q ↪o Fin n}
    (im : univ.map e.toEmbedding = Xᶜ) (F : Family n) :
    (restrict e F).card = (F.filter (Disjoint X)).card := by
  rw [← card_image_of_injective (restrict e F) (map_injective e.toEmbedding)]
  congr 1
  ext Y
  rw [mem_image, mem_filter, ← subset_compl_iff_disjoint_left, ← im, subset_map_iff]
  constructor
  · rintro ⟨A,m,rfl⟩
    exact ⟨mem_restrict.mp m, A, subset_univ _,rfl⟩
  rintro ⟨m,A,_,rfl⟩
  exact ⟨A,mem_restrict.mpr m,rfl⟩

lemma restrict_pair (hk : 1 ≤ k) (hr : 1 ≤ r)
    (ug : ∀ a ∈ G, a.card = r) (sub : H ⊆ eligible (k+1) r G) (hx : X ∈ G)
    {e : Fin q ↪o Fin n} (im : univ.map e.toEmbedding = Xᶜ) :
    restrict e H ⊆ eligible k r (restrict e G) := by
  classical
  have off (A : Finset (Fin q)) : Disjoint X (A.map e.toEmbedding) := by
    rw [← subset_compl_iff_disjoint_left, ← im, map_subset_map]
    exact subset_univ _
  intro A h
  obtain ⟨m, ins, guard⟩ := mem_filter.mp (sub (mem_restrict.mp h))
  refine mem_filter.mpr ⟨in_layer.mpr ?_, ?_, ?_⟩
  · simpa using in_layer.mp m
  · intro x out
    rw [mem_restrict, map_insert]
    exact ins _ (by rwa [mem_map'])
  rintro ⟨P,inc,sz,ds⟩
  apply guard
  rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel hk]
  apply Rigidity.matching_insert (mem_filter.mpr ⟨hx,off A⟩) (card_pos.mp (by rw [ug _ hx]; omega))
  refine ⟨P.image (map e.toEmbedding), ?_,
    by rw [card_image_of_injective _ (map_injective _), sz], ?_⟩
  · intro Y hy
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨g,d⟩ := mem_filter.mp (inc hb)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_restrict.mp g, (disjoint_map _).mpr d⟩, (off B).symm⟩
  intro a ha b hb ne
  obtain ⟨C,c,rfl⟩ := mem_image.mp ha
  obtain ⟨D,d,rfl⟩ := mem_image.mp hb
  exact (disjoint_map _).mpr (ds c d fun h => ne (congrArg _ h))

lemma restrict_shifted (e : Fin q ↪o Fin n) (sh : IsLeftShifted G) :
    IsLeftShifted (restrict e G) := by
  intro i j lt a m hj hi
  rw [mem_restrict, map_insert, map_erase]
  exact sh _ _ (e.strictMono lt) _ (mem_restrict.mp m)
    ((mem_map' e.toEmbedding).mpr hj) (fun h => hi ((mem_map' e.toEmbedding).mp h))

lemma restrict_uniform (e : Fin q ↪o Fin n) (ug : ∀ a ∈ G, a.card = r) :
    ∀ a ∈ restrict e G, a.card = r := fun _ h => by simpa using ug _ (mem_restrict.mp h)

lemma restrict_free {e : Fin q ↪o Fin n} (im : univ.map e.toEmbedding = Xᶜ)
    (free : ¬ (G.filter fun b => Disjoint b X).HasHypergraphMatching k) :
    ¬ (restrict e G).HasHypergraphMatching k := by
  rintro ⟨M,sub,num,ds⟩
  apply free
  refine ⟨M.image (map e.toEmbedding), ?_, by rw [card_image_of_injective _ (map_injective _),num],
    ?_⟩
  · intro Y hy
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_restrict.mp (sub ha), ?_⟩
    rw [disjoint_comm, ← subset_compl_iff_disjoint_left, ← im, map_subset_map]
    exact subset_univ _
  intro A hA B hB ne
  obtain ⟨C,c,rfl⟩ := mem_image.mp hA
  obtain ⟨D,d,rfl⟩ := mem_image.mp hB
  exact (disjoint_map _).mpr (ds c d fun h => ne (congrArg _ h))

/-- Denominator-cleared G-side row inequality. Here k is the smaller matching size. -/
theorem row_bound (hk : 2 ≤ k) (hr : 1 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (sh : IsLeftShifted G) (ug : ∀ a ∈ G, a.card = r)
    (sub : H ⊆ eligible (k+1) r G) (hx : X ∈ G) :
    let q := k*r-1
    (G.filter (Disjoint X)).card * star q (k-1) (r-1) +
      (H.filter (Disjoint X)).card * (q-(k-1)).choose r ≤ q.choose r * star q (k-1) (r-1) := by
  have sz : Xᶜ.card = k*r-1 := by
    rw [card_compl, Fintype.card_fin, ug _ hx, pop, Nat.succ_mul]; omega
  let e := Xᶜ.orderEmbOfFin sz
  have im : univ.map e.toEmbedding = Xᶜ := map_orderEmbOfFin_univ _ _
  have sg := restrict_shifted e sh
  have u := restrict_uniform e ug
  dsimp only
  rw [← restrict_card im, ← restrict_card im]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card
    (restrict_pair (by omega) hr ug sub hx im))) _).trans (ls _ sg u)

theorem row_lower (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (sh : IsLeftShifted G) (ug : ∀ a ∈ G, a.card = r)
    (sub : H ⊆ eligible (k+1) r G) (hx : X ∈ G) :
    (H.filter (Disjoint X)).card ≤ star (k*r-1) (k-1) (r-1) := by
  have sz : Xᶜ.card = k*r-1 := by
    rw [card_compl, Fintype.card_fin, ug _ hx, pop, Nat.succ_mul]
    omega
  let e := Xᶜ.orderEmbOfFin sz
  have im : univ.map e.toEmbedding = Xᶜ := map_orderEmbOfFin_univ _ _
  rw [← restrict_card im]
  exact ChordCut.lower_bound hk hr rfl ls (restrict_shifted e sh) (restrict_uniform e ug)
    (restrict_pair (by omega) (by omega) ug sub hx im)

end Erdos1020.Slice
end FileChordRows

/- Erdos1020General/ChordBand.lean -/
section FileChordBand
/-!
The higher-degree inequalities from the moment system for arbitrary populations.
We use wispiANt's finite filtration, generalizing the critical-size argument
in EMC.SpectralResidual (commit 028de0c3269198abdcb8d6b70db9da5092fbee82).
Here n denotes the number of points *outside* a row.
-/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

def lo (r n : ℕ) : ℝ := ((r-1:ℕ):ℝ) / (n-1:ℕ)
def hi (r n : ℕ) : ℝ := lo r n * (((r-2:ℕ):ℝ) / (n-2:ℕ))
def mult (r n j : ℕ) : ℝ := (-1 / ratio r n 1) * signed r n j

def Band (a b R W Z : ℝ) : Prop :=
  -a * R ≤ W ∧ W ≤ b * R ∧ Z ≤ (b-a)*W + a*b*R

variable {α : Type*} [DecidableEq α] {s : Finset α} {r j n : ℕ} {f : Finset α → ℝ}

def op (r : ℕ) (s : Finset α) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  (-1 / ratio r (s.card-r) 1) * K r s f X

def Higher (s : Finset α) (r : ℕ) : Prop :=
  ∀ f, Van s r 2 f → Band (lo r (s.card-r)) (hi r (s.card-r))
    (dot (layer r s) f f) (dot (layer r s) (op r s f) f)
    (dot (layer r s) (op r s f) (op r s f))

theorem lo_nonneg (r n : ℕ) : 0 ≤ lo r n := by unfold lo; positivity

theorem hi_nonneg (r n : ℕ) : 0 ≤ hi r n :=
  mul_nonneg (lo_nonneg r n) (by positivity)

theorem ratio_pos (hr : 0 < r) (hn : r ≤ n) : 0 < ratio r n 1 := by
  rw [ratio_one]
  exact div_pos (by exact_mod_cast hr) (by exact_mod_cast hr.trans_le hn)

theorem hi_le_lo (hr : 3 ≤ r) (hn : r ≤ n) : hi r n ≤ lo r n := by
  refine mul_le_of_le_one_right (lo_nonneg r n) ?_
  exact (div_le_one (by exact_mod_cast (show 0 < n-2 by omega) :
    (0:ℝ) < (n-2:ℕ))).mpr (by exact_mod_cast Nat.sub_le_sub_right hn 2)

theorem mult_two (hr : 3 ≤ r) (hn : r ≤ n) : mult r n 2 = -lo r n := by
  have hp := ratio_pos (show 0 < r by omega) hn
  rw [mult, signed, ratio_step r n 1, lo]
  field_simp

theorem mult_three (hr : 3 ≤ r) (hn : r ≤ n) : mult r n 3 = hi r n := by
  rw [mult, signed, ratio_step r n 2, hi, ← neg_eq_iff_eq_neg.mpr (mult_two hr hn)]
  unfold mult signed
  ring

theorem mult_band (hr : 3 ≤ r) (hn : r ≤ n) (hj : 2 ≤ j) :
    -lo r n ≤ mult r n j ∧ mult r n j ≤ hi r n := by
  have h := hi_nonneg r n
  have h' := hi_le_lo hr hn
  rcases hj.eq_or_lt with he | he
  · rw [← he, mult_two hr hn]
    exact ⟨le_rfl, by linarith⟩
  have h₃ : |mult r n j| ≤ hi r n := by
    rw [← abs_of_nonneg h, ← mult_three hr hn]
    simp only [mult, abs_mul, abs_signed]
    exact mul_le_mul_of_nonneg_left (ratio_antitone hn he) (abs_nonneg _)
  have he' := abs_le.mp h₃
  exact ⟨(neg_le_neg h').trans he'.1, he'.2⟩

theorem symm_op (s : Finset α) (r : ℕ) (g h : Finset α → ℝ) :
    dot (layer r s) (op r s g) h = dot (layer r s) (op r s h) g := by
  unfold op
  rw [scale, scale, dotK]

theorem van_op (hs : 2*r ≤ s.card) (hf : Van s r j f) : Van s r j (op r s f) := by
  intro B hB hc
  unfold op
  rw [scale, hf.applyK (by omega : r ≤ s.card-r) B hB hc, mul_zero]

theorem op_inc (hs : 2*r ≤ s.card) (hf : Van s r j f)
    {B : Finset α} (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer r s) (op r s f) (inc B) =
      mult r (s.card-r) B.card * dot (layer r s) f (inc B) := by
  unfold op mult
  rw [scale, hf.dotK_inc (by omega) hB hc, mul_assoc]

theorem poly_psd (hs : 2*r ≤ s.card) (hf : Van s r j f) (a b c : ℝ)
    (eig : ∀ i, j ≤ i → i ≤ r →
      0 ≤ a + b * mult r (s.card-r) i + c * mult r (s.card-r) i ^ 2) :
    0 ≤ a * dot (layer r s) f f + b * dot (layer r s) (op r s f) f +
      c * dot (layer r s) (op r s f) (op r s f) := by
  let T := fun (g : Finset α → ℝ) X => a * g X + b * op r s g X + c * op r s (op r s g) X
  have e (g u : Finset α → ℝ) : dot (layer r s) (T g) u =
      a * dot (layer r s) g u + b * dot (layer r s) (op r s g) u +
        c * dot (layer r s) (op r s u) (op r s g) := by
    unfold T
    rw [add, add, scale, scale, scale, symm_op _ _ (op r s g)]
  rw [← e]
  refine psd T ?_ ?_ f hf
  · intro g u
    rw [e, e, comm _ g u, symm_op _ _ g, comm _ (op r s u) (op r s g)]
  intro i hi hir g hg
  refine ⟨_, eig i hi hir,
    hg.lead (fun d => a + b * mult r (s.card-r) d + c * mult r (s.card-r) d ^ 2) ?_⟩
  intro B hB hc
  unfold T
  rw [add, add, scale, scale, scale, op_inc hs (van_op hs hg) hB hc, op_inc hs hg hB hc]
  ring

theorem higher (hr : 3 ≤ r) (hs : 2*r ≤ s.card) : Higher s r := by
  intro g hg
  let a := lo r (s.card-r)
  let b := hi r (s.card-r)
  have h {i : ℕ} (hi : 2 ≤ i) := mult_band hr (show r ≤ s.card-r by omega) hi
  have h₁ := poly_psd hs hg a 1 0 (fun j hj _ => by
    unfold a
    linarith only [(h hj).1])
  have h₂ := poly_psd hs hg b (-1) 0 (fun j hj _ => by
    unfold b
    linarith only [(h hj).2])
  have h₃ := poly_psd hs hg (a*b) (b-a) (-1) (fun j hj _ => by
    obtain ⟨hl,hu⟩ := h hj
    unfold a b
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)])
  dsimp [a,b] at h₁ h₂ h₃
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩

theorem Band.inflate {a b R S W Z : ℝ} (hb : Band a b R W Z) (hl : 0 ≤ a) (hu : 0 ≤ b)
    (hrs : R ≤ S) : Band a b S W Z := by
  exact ⟨(mul_le_mul_of_nonpos_left hrs (neg_nonpos.mpr hl)).trans hb.1,
    hb.2.1.trans (mul_le_mul_of_nonneg_left hrs hu),
    hb.2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hrs (mul_nonneg hl hu)) _)⟩

end Erdos1020.Slice
end
end FileChordBand

/- Erdos1020General/ChordNested.lean -/
section FileChordNested
/-! Squared norms of disjoint and nested averages between arbitrary layers.
Complementation is used to turn inclusion into disjointness. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {α : Type*} [DecidableEq α] {s : Finset α} {r t d : ℕ} {f : Finset α → ℝ}

def factor (n r t d : ℕ) := ratio r (n-t) d * ratio t (n-r) d

def CrossBound (s : Finset α) (r t d : ℕ) : Prop :=
  ∀ f, Van s r d f → dot (layer t s) (K r s f) (K r s f) ≤
    factor s.card r t d * dot (layer r s) f f

def nested (t : ℕ) (f : Finset α → ℝ) (X : Finset α) := avg (layer t X) f

def NestedBound (s : Finset α) (r t d : ℕ) : Prop :=
  ∀ f, Van s t d f → dot (layer r s) (nested t f) (nested t f) ≤
    (ratio t r d * ratio (s.card-r) (s.card-t) d) * dot (layer t s) f f

theorem factor_anti {n : ℕ} (h : r+t ≤ n) : Antitone (factor n r t) := by
  intro i j hij
  exact mul_le_mul (ratio_antitone (show r ≤ n-t by omega) hij)
    (ratio_antitone (show t ≤ n-r by omega) hij) (ratio_nonneg _ _ _) (ratio_nonneg _ _ _)

theorem cross_bound (h : r+t ≤ s.card) (d : ℕ) : CrossBound s r t d := by
  let c := factor s.card r t d
  let T := fun (g : Finset α → ℝ) X => c * g X - K t s (K r s g) X
  have E (g u : Finset α → ℝ) : dot (layer r s) (T g) u =
      c * dot (layer r s) g u - dot (layer t s) (K r s u) (K r s g) := by
    unfold T
    rw [sub, scale, dotK]
  intro f hf
  rw [← sub_nonneg]
  change 0 ≤ c * _ - _
  rw [← E]
  refine psd T ?_ ?_ f hf
  · intro g u
    rw [E, E, comm _ g u, comm (layer t s)]
  intro j hj _ g hg
  refine ⟨_, sub_nonneg.mpr (factor_anti h hj),
    hg.lead (fun i => c - factor s.card r t i) ?_⟩
  intro B hB hc
  unfold T factor
  rw [sub, scale, (hg.applyK (l := t) (by omega)).dotK_inc (by omega) hB hc,
    hg.dotK_inc (by omega) hB hc, ← mul_assoc (signed _ _ _), signed, signed,
    mul_mul_mul_comm ((-1:ℝ)^B.card) (ratio _ _ _), ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul, sub_mul]

theorem cross_contract (h : r+t ≤ s.card) (f : Finset α → ℝ) :
    dot (layer t s) (K r s f) (K r s f) ≤ dot (layer r s) f f := by
  have hf : Van s r 0 f := fun _ _ e => False.elim (Nat.not_lt_zero _ e)
  simpa [factor, ratio] using cross_bound h 0 f hf

theorem nested_bound (ht : t ≤ r) (hr : r ≤ s.card) (d : ℕ) : NestedBound s r t d := by
  intro f hf
  have e : dot (layer r s) (nested t f) (nested t f) =
      dot (layer r s) (K (s.card-r) s (K t s f)) (K (s.card-r) s (K t s f)) := by
    exact avg_congr fun X hX => by rw [K_compl hr t f hX]; rfl
  rw [e]
  apply le_trans (cross_contract (show (s.card-r)+r ≤ s.card by omega) _)
  have he := cross_bound (show t+(s.card-r) ≤ s.card by omega) d f hf
  rw [factor, Nat.sub_sub_self hr] at he
  exact he

theorem nested_variance (ht : t ≤ r) (hr : r ≤ s.card) (f : Finset α → ℝ) :
    let a := avg (layer t s) f
    avg (layer r s) (fun X => (nested t f X - a)^2) ≤
      ((t:ℝ)/r * (((s.card-r:ℕ):ℝ)/(s.card-t:ℕ))) *
      avg (layer t s) (fun X => (f X - a)^2) := by
  intro a
  let g X := f X - a
  have hg : Van s t 1 g := Van.centered (by
    rw [show g = _ from rfl, avg_sub, avg_const (powersetCard_nonempty.mpr (ht.trans hr))]
    exact sub_self _)
  have he := nested_bound ht hr 1 g hg
  rw [ratio_one, ratio_one] at he
  simp only [sq]
  apply le_trans (le_of_eq ?_) he
  apply avg_congr
  intro X hX
  have hc : t ≤ X.card := (mem_powersetCard.mp hX).2.symm ▸ ht
  unfold nested g
  rw [avg_sub, avg_const (powersetCard_nonempty.mpr hc)]


end Erdos1020.Slice
end
end FileChordNested
