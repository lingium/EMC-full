module

public import Vendor.Erdos1020General.Definitions
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Tactic.Linarith

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/TwinShift.lean -/
section FileTwinShift
/-! Singleton compression for matchings. The transposition argument adapts
RouteSwap from the companion proof. The decreasing sum follows Mathlib's
KruskalKatona compression argument (Bhavik Mehta and Yaël Dillies, Apache 2.0). -/

namespace Erdos1020
open Finset
open scoped FinsetFamily

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def IsLeftShifted {n : ℕ} (F : Family n) : Prop :=
  ∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F

namespace Twin
variable {n k r : ℕ} {F : Family n} {i j : Fin n} {a : Finset (Fin n)}

private def flip (i j : Fin n) (a : Finset (Fin n)) :=
  a.map (Equiv.swap i j).toEmbedding

private lemma twice (a : Finset (Fin n)) : flip i j (flip i j a) = a := by
  rw [flip, flip, map_map, ← Equiv.trans_toEmbedding, Equiv.swap_swap]
  simp

lemma slide (hj : j ∈ a) (hi : i ∉ a) :
    UV.compress {i} {j} a = insert i (a.erase j) := by
  rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr hi)
    (singleton_subset_iff.mpr hj)]
  ext x
  have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
  by_cases h : x = i
  · subst x; simp [ne]
  simp [h, and_comm]

private lemma compress_eq (hi : i ∉ a) : UV.compress {i} {j} a = flip i j a := by
  by_cases hj : j ∈ a
  · rw [slide hj hi]
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    ext x
    rw [flip, mem_map_equiv, Equiv.symm_swap]
    by_cases xi : x = i
    · subst x; simp [hj]
    by_cases xj : x = j
    · subst x; simp [hi, ne]
    simp [Equiv.swap_apply_of_ne_of_ne xi xj, xi, xj]
  rw [UV.compress, ite_eq_right (fun h => hj (singleton_subset_iff.mp h.2))]
  ext x
  rw [flip, mem_map_equiv, Equiv.symm_swap]
  by_cases xi : x = i
  · subst x; simp [hj, hi]
  by_cases xj : x = j
  · subst x; simp [hi, hj]
  rw [Equiv.swap_apply_of_ne_of_ne xi xj]

/-- If one matching edge is new, transpose the two vertices in *every* edge.
All other edges avoid the new vertex and so transpose back into F. -/
theorem compress_free (i j : Fin n) (free : ¬ F.HasHypergraphMatching k) :
    ¬ (𝓒 {i} {j} F).HasHypergraphMatching k := by
  rintro ⟨M, sub, sz, pair⟩
  apply free
  by_cases h : M ⊆ F
  · exact ⟨M, h, sz, pair⟩
  obtain ⟨a, ha, na⟩ := not_subset.mp h
  have ia := singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem (sub ha) na)
  refine ⟨M.image (flip i j), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    rcases UV.mem_compression.mp (sub he) with h | ⟨ne, u, hu, eq⟩
    · have ie : i ∉ e := disjoint_left.mp (pair ha he (fun eq => na (eq.symm ▸ h.1))) ia
      rw [← compress_eq ie]
      exact h.2
    · have iu : i ∉ u := by
        intro m
        rw [UV.compress, ite_eq_right (fun p => disjoint_singleton_left.mp p.1 m)] at eq
        exact ne (eq ▸ hu)
      rw [← eq, compress_eq iu, twice]
      exact hu
  · rw [card_image_of_injective _ (Function.LeftInverse.injective (g := flip i j) twice), sz]
  · intro b hb c hc ne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
    exact (disjoint_map _).mpr (pair hu hv fun h => ne (congrArg _ h))

private def weight (F : Family n) := ∑ a ∈ F, ∑ x ∈ a, x.val

private lemma decreases (lt : i < j) (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a)
    (out : insert i (a.erase j) ∉ F) : weight (𝓒 {i} {j} F) < weight F := by
  have ne : {b ∈ F | UV.compress {i} {j} b ∉ F}.Nonempty :=
    ⟨a, mem_filter.mpr ⟨ha, by rwa [slide hj hi]⟩⟩
  rw [UV.compression, weight, weight, sum_union UV.compress_disjoint]
  conv_rhs => rw [← filter_union_filter_not_eq (fun b => UV.compress {i} {j} b ∈ F) F]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  refine sum_lt_sum_of_nonempty ne fun b hb => ?_
  obtain ⟨m, off⟩ := mem_filter.mp hb
  have cond : Disjoint ({i} : Finset (Fin n)) b ∧ ({j} : Finset (Fin n)) ≤ b := by
    by_contra no
    rw [UV.compress, ite_eq_right no] at off
    exact off m
  have jb := singleton_subset_iff.mp cond.2
  have ib := disjoint_singleton_left.mp cond.1
  rw [slide jb ib, sum_insert (fun h => ib (mem_of_mem_erase h))]
  exact (Nat.add_lt_add_right (show i.val < j.val from lt) _).trans_eq
    (add_sum_erase b Fin.val jb)

/-- A property need only be preserved at shifts which actually move a set. -/
theorem shift_free_with (P : Family n → Prop)
    (stable : ∀ W, P W → ∀ i j : Fin n, i < j → ∀ a ∈ W, j ∈ a → i ∉ a →
      insert i (a.erase j) ∉ W → P (𝓒 {i} {j} W))
    (F : Family n) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) (init : P F) :
    ∃ G : Family n, G.card = F.card ∧ (∀ a ∈ G, a.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ IsLeftShifted G ∧ P G := by
  by_cases h : IsLeftShifted F
  · exact ⟨F, rfl, u, free, h, init⟩
  unfold IsLeftShifted at h
  push Not at h
  obtain ⟨i, j, lt, a, ha, hj, hi, out⟩ := h
  have unif : (F : Set (Finset (Fin n))).Sized r := fun _ m => u _ m
  obtain ⟨G, sz, ug, fg, sg, ok⟩ := shift_free_with P stable (𝓒 {i} {j} F)
    (fun _ m => unif.uvCompression (by simp) m) (compress_free i j free)
    (stable F init i j lt a ha hj hi out)
  exact ⟨G, sz.trans (UV.card_compression _ _ _), ug, fg, sg, ok⟩
termination_by weight F
decreasing_by exact decreases lt ha hj hi out

theorem shift_free (F : Family n) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) :
    ∃ G : Family n, G.card = F.card ∧ (∀ a ∈ G, a.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ IsLeftShifted G := by
  obtain ⟨G,sz,ug,fg,sg,_⟩ := shift_free_with (fun _ => True) (by simp) F u free trivial
  exact ⟨G,sz,ug,fg,sg⟩

end Twin
end Erdos1020
end FileTwinShift

/- Erdos1020General/TwinSections.lean -/
section FileTwinSections
/-! The two last-vertex sections in TwinEndTower. Working on actual sections
avoids constructing the maximal filling or counting its deeper layers. -/

namespace Erdos1020
open Finset
namespace Twin
variable {n k r : ℕ}

def layer (n r : ℕ) : Family n := univ.powersetCard r

@[simp] theorem in_layer {a : Finset (Fin n)} : a ∈ layer n r ↔ a.card = r := by
  simp [layer]

@[simp] theorem layer_size : (layer n r).card = n.choose r := by simp [layer]

def Completes (G H : Family n) : Prop :=
  ∀ a ∈ H, ∀ x : Fin n, x ∉ a → insert x a ∈ G

/-- B₁(G) with both the insertion test and the matching test. -/
noncomputable def eligible (k r : ℕ) (G : Family n) : Family n := by
  classical
  exact (layer n (r - 1)).filter fun a =>
    (∀ x : Fin n, x ∉ a → insert x a ∈ G) ∧
    ¬ (G.filter fun b => Disjoint b a).HasHypergraphMatching (k - 1)

def star (n s r : ℕ) := n.choose r - (n - s).choose r

end Twin
open Twin

/-- The LS chord inequality, with q = kr−1 and s = k−1. Clearing the
density denominators gives |G| S(q,s,r−1) + |B₁| C(q−s,r) ≤ C(q,r) S(q,s,r−1).
At rank one both coefficients vanish and the bridge needs no hypothesis. -/
def LSStatement (k r : ℕ) : Prop :=
  let q := k * r - 1
  let s := k - 1
  ∀ G : Family q, IsLeftShifted G → (∀ a ∈ G, a.card = r) →
    G.card * star q s (r - 1) + (eligible k r G).card * (q - s).choose r ≤
      q.choose r * star q s (r - 1)

/-- Equivalently, test every admissible pair. Only G must be shifted.
No maximality or shifting assumption is needed on H. -/
theorem ls_iff_pairs (k r : ℕ) :
    LSStatement k r ↔
      let q := k * r - 1
      let s := k - 1
      ∀ G H : Family q, IsLeftShifted G → (∀ a ∈ G, a.card = r) →
        (∀ a ∈ H, a.card = r - 1) → Completes G H →
        (∀ a ∈ H, ¬ (G.filter fun b => Disjoint b a).HasHypergraphMatching s) →
        G.card * star q s (r - 1) + H.card * (q - s).choose r ≤
          q.choose r * star q s (r - 1) := by
  classical
  constructor
  · intro ls q s G H sh ug uh ins free
    have sub : H ⊆ eligible k r G := fun a ha =>
      mem_filter.mpr ⟨in_layer.mpr (uh a ha), ins _ ha, free _ ha⟩
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sub)) _)
      (ls G sh ug)
  · intro test G sh ug
    apply test G (eligible k r G) sh ug
    · exact fun _ ha => in_layer.mp (mem_filter.mp ha).1
    · exact fun _ ha => (mem_filter.mp ha).2.1
    · exact fun _ ha => (mem_filter.mp ha).2.2

namespace Twin
variable {n k r : ℕ} {F : Family (n+1)} {a b : Finset (Fin n)} {t : Bool}

def liftEdge (t : Bool) (a : Finset (Fin n)) : Finset (Fin (n+1)) :=
  if t then insert (Fin.last n) (a.map Fin.castSuccEmb) else a.map Fin.castSuccEmb

@[simp] lemma old {x : Fin n} : x.castSucc ∈ liftEdge t a ↔ x ∈ a := by
  cases t <;> simp [liftEdge]

private lemma inj (t : Bool) : Function.Injective (liftEdge (n := n) t) := by
  intro a b eq
  ext x
  rw [← old (t := t), eq, old]

private lemma diff (a b : Finset (Fin n)) : liftEdge false a ≠ liftEdge true b := by
  intro h
  have m : Fin.last n ∈ liftEdge false a := h.symm ▸
    (by simp [liftEdge] : Fin.last n ∈ liftEdge true b)
  simp [liftEdge] at m

def part (F : Family (n+1)) (t : Bool) : Family n :=
  univ.filter fun a => liftEdge t a ∈ F

@[simp] lemma mem_part : a ∈ part F t ↔ liftEdge t a ∈ F := by simp [part]

theorem split_card (F : Family (n+1)) :
    F.card = (part F false).card + (part F true).card := by
  let L := (part F false).image (liftEdge false)
  let R := (part F true).image (liftEdge true)
  have dis : Disjoint L R := by
    refine disjoint_left.mpr fun x l r => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp l
    obtain ⟨b, _, e⟩ := mem_image.mp r
    exact diff _ _ e.symm
  have eq : F = L ∪ R := by
    apply Subset.antisymm
    · intro X m
      let a := (univ : Finset (Fin n)).filter fun i => i.castSucc ∈ X
      have ex : ∃ t, X = liftEdge t a := by
        refine ⟨decide (Fin.last n ∈ X), ?_⟩
        ext i
        induction i using Fin.lastCases with
        | last => by_cases h : Fin.last n ∈ X <;> simp [liftEdge, h]
        | cast i => rw [old]; simp [a]
      obtain ⟨t, h⟩ := ex
      have v := mem_image_of_mem (liftEdge t) (mem_part.mpr (h ▸ m : liftEdge t a ∈ F))
      cases t
      · exact mem_union_left _ (h.symm ▸ v : X ∈ L)
      · exact mem_union_right _ (h.symm ▸ v : X ∈ R)
    · apply union_subset <;> intro x hx <;>
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx <;> exact mem_part.mp ha
  exact (congrArg card eq).trans ((card_union_of_disjoint dis).trans
    (congrArg₂ (· + ·) (card_image_of_injective _ (inj false)) (card_image_of_injective _ (inj true))))

lemma delete_uniform (u : ∀ a ∈ F, a.card = r) : ∀ a ∈ part F false, a.card = r := by
  intro a h
  simpa [liftEdge] using u _ (mem_part.mp h)

lemma link_uniform (u : ∀ a ∈ F, a.card = r + 1) : ∀ a ∈ part F true, a.card = r := by
  intro a h
  simpa [liftEdge] using u _ (mem_part.mp h)

lemma part_shifted (sh : IsLeftShifted F) (t : Bool) : IsLeftShifted (part F t) := by
  intro i j ij e he hj hi
  have h := sh _ _ (Fin.castSucc_lt_castSucc_iff.mpr ij) _ (mem_part.mp he)
    (old.mpr hj) (fun v => hi (old.mp v))
  rw [mem_part]
  convert h using 1
  ext z
  induction z using Fin.lastCases with
  | last => cases t <;> simp [liftEdge, (Fin.castSucc_lt_last j).ne.symm]
  | cast z => simp

lemma completes (sh : IsLeftShifted F) : Completes (part F false) (part F true) := by
  intro a ha x hx
  have h := sh _ _ (Fin.castSucc_lt_last x) _ (mem_part.mp ha)
    (by simp [liftEdge]) (fun h => hx (old.mp h))
  apply mem_part.mpr
  simpa [liftEdge] using h

/-- Deleting the penultimate vertex in the last link gives a subset of
the previous link by shifting the last vertex to the penultimate one. -/
theorem next_link {W : Family (n+1+1)} (sh : IsLeftShifted W) :
    part (part W true) false ⊆ part (part W false) true := by
  intro a ha
  apply mem_part.mpr
  exact completes sh _ (mem_part.mp ha) (Fin.last n) (by simp [liftEdge])

private lemma low_disjoint : Disjoint b a → Disjoint (liftEdge false b) (liftEdge t a) := by
  intro d
  apply disjoint_left.mpr
  intro i
  induction i using Fin.lastCases with
  | last => simp [liftEdge]
  | cast i => rw [old, old]; exact fun x y => disjoint_left.mp d x y

lemma delete_free (free : ¬ F.HasHypergraphMatching k) :
    ¬ (part F false).HasHypergraphMatching k := by
  rintro ⟨P, sub, sz, pair⟩
  apply free
  refine ⟨P.image (liftEdge false), ?_, by rw [card_image_of_injective _ (inj _), sz], ?_⟩
  · intro b hb
    obtain ⟨a, m, rfl⟩ := mem_image.mp hb
    exact mem_part.mp (sub m)
  intro x hx y hy ne
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  exact low_disjoint (pair hb ha fun h => ne (congrArg _ h))

theorem first_link (hk : 1 ≤ k) (sh : IsLeftShifted F) (u : ∀ a ∈ F, a.card = r + 1)
    (free : ¬ F.HasHypergraphMatching k) :
    part F true ⊆ eligible k (r+1) (part F false) := by
  classical
  intro a ha
  refine mem_filter.mpr ⟨in_layer.mpr (link_uniform u a ha), completes sh _ ha, ?_⟩
  rintro ⟨P, sub, sz, pair⟩
  apply free
  refine ⟨insert (liftEdge true a) (P.image (liftEdge false)), ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | m
    · exact mem_part.mp ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp m
    exact mem_part.mp (mem_filter.mp (sub hb)).1
  · rw [card_insert_of_notMem, card_image_of_injective _ (inj _), sz, Nat.sub_add_cancel hk]
    intro hx
    obtain ⟨b, _, e⟩ := mem_image.mp hx
    exact diff _ _ e
  intro x hx y hy ne
  rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
  · exact (ne rfl).elim
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact (low_disjoint (mem_filter.mp (sub hb)).2).symm
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact low_disjoint (mem_filter.mp (sub hb)).2
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
  exact low_disjoint (pair hb hc fun h => ne (congrArg _ h))

end Twin
end Erdos1020
end FileTwinSections

/- Erdos1020General/TwinColex.lean -/
section FileTwinColex
/-
Companion proof excerpts adapted in TwinColex, TwinSections and TwinShift

MIT License

Copyright (c) 2026 Rasmus Hjulskov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/-! A discrete Lovász bound between consecutive binomial coefficients.
Adapted from TwinEndColex and TwinEndShadow (Rasmus Hjulskov, 2026).
The crucial refinement is to count extensions in the supporting (t+1)-block,
instead of the entire ground set. This gives the exact secant slope. -/

namespace Erdos1020.Twin
open Finset Finset.Colex
open scoped FinsetFamily
variable {n k t : ℕ} {A : Family n}

private theorem initial {v : ℕ} (h : v ≤ n.choose k) :
    ∃ B : Family n, B.card = v ∧ IsInitSeg B k := by
  induction v with
  | zero => exact ⟨∅, rfl, by simp [IsInitSeg, Set.Sized]⟩
  | succ v ih =>
    obtain ⟨U, sz, iU⟩ := ih (by omega)
    have ex : (layer n k \ U).Nonempty := by
      rw [sdiff_nonempty]
      intro sub
      have t := card_le_card sub
      rw [layer_size, sz] at t
      omega
    obtain ⟨a, ma, low⟩ := exists_min_image _ toColex ex
    obtain ⟨ha, nu⟩ := mem_sdiff.mp ma
    refine ⟨insert a U, by rw [card_insert_of_notMem nu, sz], ?_, ?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl | m
      · exact in_layer.mp ha
      exact iU.1 m
    rintro b c hb ⟨lt, cc⟩
    apply mem_insert_of_mem
    rcases mem_insert.mp hb with rfl | m
    · by_contra x
      exact lt.not_ge (low _ (mem_sdiff.mpr ⟨in_layer.mpr cc, x⟩))
    exact iU.2 m ⟨lt, cc⟩

private theorem block (h : t ≤ n) (k : ℕ) :
    ∃ S : Finset (Fin n), S.card = t ∧ IsInitSeg (S.powersetCard k) k := by
  rcases h.eq_or_lt with rfl | lt
  · refine ⟨univ, by simp, Set.sized_powersetCard _ _, ?_⟩
    exact fun _ _ _ p => mem_powersetCard.mpr ⟨subset_univ _, p.2⟩
  let z : Fin n := ⟨t, lt⟩
  refine ⟨Iio z, Fin.card_Iio z, Set.sized_powersetCard _ _, ?_⟩
  rintro a b ha ⟨p, cb⟩
  have d := (mem_powersetCard.mp ha).1
  exact mem_powersetCard.mpr ⟨fun x hx =>
    mem_Iio.mpr (forall_lt_mono p.le (fun _ m => mem_Iio.mp (d m)) x hx), cb⟩

private theorem nested {B : Family n} (ia : IsInitSeg A k) (ib : IsInitSeg B k)
    (h : A.card ≤ B.card) : A ⊆ B := by
  rcases ia.total ib with p | p
  · exact p
  exact (eq_of_subset_of_card_le p h).symm.subset

private theorem touch (H T : Family n) {p q : ℕ}
    (l : ∀ a ∈ H, p ≤ (T.filter fun b => b ⊆ a).card)
    (u : ∀ b ∈ T, (H.filter fun a => b ⊆ a).card ≤ q) :
    H.card*p ≤ T.card*q := by
  calc
    H.card*p = ∑ _x ∈ H, p := by simp
    _ ≤ ∑ a ∈ H, (T.filter fun b => b ⊆ a).card := sum_le_sum l
    _ = ∑ b ∈ T, (H.filter fun a => b ⊆ a).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ T, q := sum_le_sum u
    _ = T.card*q := by simp

private theorem block_shadow {S : Finset (Fin n)} (sz : k+1 ≤ S.card)
    (sub : S.powersetCard (k+1) ⊆ A) :
    S.powersetCard k ⊆ ∂ A := by
  intro b hb
  obtain ⟨d, h⟩ := mem_powersetCard.mp hb
  obtain ⟨x, hx⟩ := sdiff_nonempty.mpr (show ¬S ⊆ b by
    intro w
    have t := card_le_card w
    omega)
  obtain ⟨sx, nx⟩ := mem_sdiff.mp hx
  have m : insert x b ∈ S.powersetCard (k+1) :=
    mem_powersetCard.mpr ⟨insert_subset sx d, by rw [card_insert_of_notMem nx, h]⟩
  simpa only [erase_insert nx] using erase_mem_shadow (sub m) (mem_insert_self x b)

/-- Count deletions outside the chosen block, keeping one fixed outsider. -/
private theorem beyond {S T : Finset (Fin n)} (sz : k+1 ≤ S.card)
    (u : (A : Set (Finset (Fin n))).Sized (k+1)) (sub : S.powersetCard (k+1) ⊆ A)
    (cap : A ⊆ T.powersetCard (k+1)) :
    (A.card-S.card.choose (k+1))*k ≤ ((∂ A).card-S.card.choose k)*(T.card-k) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_sdiff_of_subset sub,
      ← card_sdiff_of_subset (block_shadow sz sub)]
  apply touch
  · intro a ha
    obtain ⟨ma, na⟩ := mem_sdiff.mp ha
    have ca := u ma
    obtain ⟨i, hi⟩ := sdiff_nonempty.mpr (show ¬a ⊆ S from fun e =>
      na (mem_powersetCard.mpr ⟨e, ca⟩))
    obtain ⟨ia, is⟩ := mem_sdiff.mp hi
    have e : ((a.erase i).image a.erase).card = k := by
      rw [card_image_of_injOn (a.erase_injOn.mono (coe_subset.mpr (erase_subset _ _))),
        card_erase_of_mem ia, ca]
      omega
    apply e.ge.trans
    apply card_le_card
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    obtain ⟨ne, xa⟩ := mem_erase.mp hx
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨erase_mem_shadow ma xa, ?_⟩, erase_subset _ _⟩
    exact fun h => is ((mem_powersetCard.mp h).1 (mem_erase.mpr ⟨ne.symm, ia⟩))
  · intro b hb
    have cb : b.card = k := by simpa using u.shadow (mem_sdiff.mp hb).1
    have bt : b ⊆ T := by
      obtain ⟨a, ma, x, _, rfl⟩ := mem_shadow_iff.mp (mem_sdiff.mp hb).1
      exact (erase_subset _ _).trans (mem_powersetCard.mp (cap ma)).1
    have e : ((T \ b).image fun x => insert x b).card = T.card-k := by
      rw [card_image_of_injOn ((insert_inj_on' b).mono
        (show (↑(T \ b) : Set (Fin n)) ⊆ ↑bᶜ from fun _ h =>
          mem_compl.mpr (mem_sdiff.mp h).2)), card_sdiff_of_subset bt, cb]
    apply le_trans _ e.le
    apply card_le_card
    intro a ha
    obtain ⟨ma, ba⟩ := mem_filter.mp ha
    have ca := u (mem_sdiff.mp ma).1
    obtain ⟨x, hx, rfl⟩ := exists_eq_insert_iff.mpr ⟨ba, by omega⟩
    have xt := (mem_powersetCard.mp (cap (mem_sdiff.mp ma).1)).1 (mem_insert_self _ _)
    exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨xt, hx⟩, rfl⟩

theorem secant (ht : t < n) (sz : k+1 ≤ t)
    (u : (A : Set (Finset (Fin n))).Sized (k+1))
    (lo : t.choose (k+1) ≤ A.card) (hi : A.card ≤ (t+1).choose (k+1)) :
    t.choose k * (t+1-k) + A.card * k ≤
      (∂ A).card * (t+1-k) + t.choose (k+1) * k := by
  obtain ⟨B, eq, init⟩ := initial (hi.trans (Nat.choose_le_choose _ ht))
  have kk := kruskal_katona u eq.le init
  obtain ⟨S, cs, iseg⟩ := block ht.le (k+1)
  obtain ⟨T, ct, it⟩ := block (show t+1 ≤ n from ht) (k+1)
  have sub := nested iseg init (by rwa [card_powersetCard, cs, eq])
  have cap := nested init it (by rwa [card_powersetCard, ct, eq])
  have size : k+1 ≤ S.card := cs.symm ▸ sz
  have h := beyond size init.1 sub cap
  have l := card_le_card (block_shadow size sub)
  rw [card_powersetCard, cs] at l
  rw [cs, ct, eq, Nat.sub_mul, Nat.sub_mul] at h
  have h₁ := Nat.mul_le_mul_right k lo
  have h₂ := Nat.mul_le_mul_right (t+1-k) l
  have h₃ := Nat.mul_le_mul_right (t+1-k) kk
  omega

end Erdos1020.Twin
end FileTwinColex

/- Erdos1020General/TwinChord.lean -/
section FileTwinChord
/-! Discrete shadow interpolation. Each consecutive secant supports the
whole binomial curve from above. Pick the secant bracketing the actual
number of holes and combine it with the two endpoint inequalities.
All weights are natural numbers, with common denominator c+p. -/

namespace Erdos1020.Twin
open Finset
open scoped FinsetFamily
variable {n m d s c p : ℕ} {A G H : Family n}

/-- The line through the points at t and t+1 has slope d/(t+1-d). -/
private lemma support (t u d : ℕ) :
    u.choose d * (t+1-d) + t.choose (d+1) * d ≤
    t.choose d * (t+1-d) + u.choose (d+1) * d := by
  cases d with
  | zero => simp
  | succ d =>
    rcases le_total u t with h | h
    · induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i hi ih =>
        rw [Nat.choose_succ_succ i (d+1), Nat.choose_succ_succ i d] at ih
        have hmul := Nat.mul_le_mul_left (i.choose d)
          (show i-d ≤ t+1-(d+1) by omega)
        rw [← Nat.choose_succ_right_eq] at hmul
        linarith only [hmul, ih]
    · induction u, h using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        rw [Nat.choose_succ_succ i (d+1), Nat.choose_succ_succ i d]
        have hmul := Nat.mul_le_mul_left (i.choose d)
          (show t+1-(d+1) ≤ i-d by omega)
        rw [← Nat.choose_succ_right_eq] at hmul
        linarith only [hmul, ih]

private lemma bracket {v : ℕ} (hm : m < n) (lo : m.choose d ≤ v) (hi : v ≤ n.choose d) :
    ∃ t, m ≤ t ∧ t < n ∧ t.choose d ≤ v ∧ v ≤ (t+1).choose d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n.choose d ≤ v
    · exact ⟨n, by omega, by omega, h, hi⟩
    have ne : m ≠ n := fun e => h (e ▸ lo)
    obtain ⟨t, l, r, a, b⟩ := ih (by omega) (by omega)
    exact ⟨t, l, by omega, a, b⟩

theorem shadow_chord (size : d+1 ≤ m) (hm : m < n)
    (u : (A : Set (Finset (Fin n))).Sized (d+1))
    (lo : m.choose (d+1) ≤ A.card)
    (h : c * n.choose (d+1) + p * m.choose (d+1) ≤ (c+p) * A.card) :
    c * n.choose d + p * m.choose d ≤ (c+p) * (∂ A).card := by
  have cap : A.card ≤ n.choose (d+1) := by
    rw [← layer_size]
    exact card_le_card fun _ ha => in_layer.mpr (u ha)
  obtain ⟨t, mt, tn, l, r⟩ := bracket hm lo cap
  have line := secant tn (size.trans mt) u l r
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t+1-d by omega)
  linarith only [Nat.mul_le_mul_left (c+p) line, Nat.mul_le_mul_right d h,
    Nat.mul_le_mul_left c (support t n d), Nat.mul_le_mul_left p (support t m d)]

lemma star_split (n s r : ℕ) : star n s r + (n-s).choose r = n.choose r :=
  Nat.sub_add_cancel (Nat.choose_le_choose _ (Nat.sub_le _ _))

/-- The same fraction of the star bound propagates from any layer to
all lower sets whose every one-point completion lies in that layer. -/
theorem link_chord (size : d+1 ≤ n-s) (hs : 0 < s) (pos : 0 < c+p)
    (ug : ∀ a ∈ G, a.card = d+1) (uh : ∀ a ∈ H, a.card = d)
    (ins : Completes G H) (h : (c+p) * G.card ≤ p * star n s (d+1)) :
    (c+p) * H.card ≤ p * star n s d := by
  let U := layer n (d+1) \ G
  have u : (U : Set (Finset (Fin n))).Sized (d+1) :=
    fun _ m => in_layer.mp (mem_sdiff.mp m).1
  have count : U.card + G.card = n.choose (d+1) := by
    rw [← layer_size, ← card_sdiff_add_card_eq_card (show G ⊆ layer n (d+1) from
      fun _ m => in_layer.mpr (ug _ m))]
  have few : G.card ≤ star n s (d+1) :=
    Nat.le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right _ (by omega))) pos
  have split := star_split n s (d+1)
  have lo : (n-s).choose (d+1) ≤ U.card := by omega
  have weighted : c * n.choose (d+1) + p * (n-s).choose (d+1) ≤ (c+p) * U.card := by
    linarith only [h, congrArg (fun x => (c+p)*x) count, congrArg (fun x => p*x) split]
  have low := shadow_chord size (by omega) u lo weighted
  have sub : ∂ U ⊆ layer n d \ H := by
    intro b hb
    refine mem_sdiff.mpr ⟨in_layer.mpr (by simpa using u.shadow hb), ?_⟩
    obtain ⟨a, ha, x, hx, rfl⟩ := mem_shadow_iff.mp hb
    intro m
    have e := ins _ m x (notMem_erase _ _)
    rw [insert_erase hx] at e
    exact (mem_sdiff.mp ha).2 e
  have upper := Nat.add_le_add_right (card_le_card sub) H.card
  rw [card_sdiff_add_card_eq_card (show H ⊆ layer n d from fun _ m => in_layer.mpr (uh _ m)),
    layer_size] at upper
  linarith only [low, Nat.mul_le_mul_left (c+p) upper,
    congrArg (fun x => p*x) (star_split n s d)]

end Erdos1020.Twin
end FileTwinChord

/- Erdos1020General/TwinTower.lean -/
section FileTwinTower
/-! The TwinEnd tower, in inequality form. We propagate a *single* pair
of clique/star weights through all last-vertex sections by Pascal's identity.
No conjecture on a smaller rank or a deeper link is needed. -/

namespace Erdos1020.Twin
open Finset
variable {n q k d s c p : ℕ}

lemma pascal (hs : s ≤ n) (r : ℕ) :
    star (n+1) s (r+1) = star n s (r+1) + star n s r := by
  have h := star_split (n+1) s (r+1)
  rw [show n+1-s = n-s+1 by omega, Nat.choose_succ_succ', Nat.choose_succ_succ'] at h
  have h₁ := star_split n s (r+1)
  have h₂ := star_split n s r
  omega

lemma start {G H : Family q} (size : d+2 ≤ q-s) (hs : 0 < s)
    (ug : ∀ a ∈ G, a.card = d+2) (uh : ∀ a ∈ H, a.card = d+1)
    (ins : Completes G H)
    (line : G.card * star q s (d+1) + H.card * (q-s).choose (d+2) ≤
      q.choose (d+2) * star q s (d+1)) :
    ∃ c p : ℕ, 0 < c+p ∧
      (c+p) * G.card ≤ c * q.choose (d+2) + p * star q s (d+2) ∧
      (c+p) * H.card ≤ p * star q s (d+1) := by
  by_cases small : G.card ≤ star q s (d+2)
  · refine ⟨0, 1, by decide, by simpa, ?_⟩
    exact link_chord size hs (by decide) ug uh ins (by simpa)
  let w := star q s (d+1)
  have positive : 0 < w := by
    have le := Nat.choose_le_choose (d+1) (show q-s+1 ≤ q by omega)
    rw [Nat.choose_succ_succ'] at le
    have h := Nat.choose_pos (show d ≤ q-s by omega)
    unfold w star
    omega
  have split := star_split q s (d+2)
  have bh : H.card ≤ w := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos size)
    have h := Nat.mul_le_mul_right w (le_of_not_ge small)
    change G.card * w + _ ≤ _ * w at line
    linarith only [line, h, congrArg (fun x => x*w) split]
  refine ⟨w-H.card, H.card, ?_⟩
  rw [Nat.sub_add_cancel bh]
  refine ⟨positive, ?_, le_of_eq (Nat.mul_comm _ _)⟩
  change G.card * w + _ ≤ _ * w at line
  linarith only [line, congrArg (fun x => x * q.choose (d+2)) (Nat.sub_add_cancel bh),
    congrArg (fun x => H.card*x) split]

lemma combine {F : Family (n+1)} (hs : s ≤ n)
    (a : (c+p) * (part F false).card ≤ c * q.choose (d+2) + p * star n s (d+2))
    (b : (c+p) * (part F true).card ≤ p * star n s (d+1)) :
    (c+p) * F.card ≤ c * q.choose (d+2) + p * star (n+1) s (d+2) := by
  rw [split_card F, Nat.mul_add, pascal hs, Nat.mul_add p, ← Nat.add_assoc]
  exact Nat.add_le_add a b

/-- Deletion is bounded by the mixture, and the link by its star term.
In the next step the new link splits into a subset of the previous link
and a family controlled by the shadow chord. -/
theorem tower (hk : 2 ≤ k) (eq : q = k*(d+2)-1) (size : d+2 ≤ q-(k-1))
    (ls : LSStatement k (d+2)) (hn : q ≤ n)
    (F : Family (n+1)) (sh : IsLeftShifted F) (u : ∀ a ∈ F, a.card = d+2)
    (free : ¬ F.HasHypergraphMatching k) :
    ∃ c p : ℕ, 0 < c+p ∧
      (c+p) * (part F false).card ≤ c * q.choose (d+2) + p * star n (k-1) (d+2) ∧
      (c+p) * (part F true).card ≤ p * star n (k-1) (d+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    subst q
    apply start size (by omega) (delete_uniform u) (link_uniform u) (completes sh)
    have h := ls (part F false) (part_shifted sh false) (delete_uniform u)
    exact le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (card_le_card (first_link (by omega) sh u free))) _) h
  | succ n hn ih =>
    obtain ⟨c, p, pos, a, b⟩ := ih _ (part_shifted sh false) (delete_uniform u) (delete_free free)
    refine ⟨c, p, pos, combine (by omega) a b, ?_⟩
    have sub := (Nat.mul_le_mul_left (c+p) (card_le_card (next_link sh))).trans b
    have more := link_chord (show d+1 ≤ n-(k-1) by omega) (by omega) pos
      (delete_uniform (link_uniform u)) (link_uniform (link_uniform u))
      (completes (part_shifted sh true)) sub
    rw [split_card (part F true), Nat.mul_add, pascal (by omega), Nat.mul_add p]
    exact Nat.add_le_add sub more

theorem upper (hk : 2 ≤ k) (eq : q = k*(d+2)-1) (ls : LSStatement k (d+2))
    (hn : q ≤ n) (F : Family (n+1)) (u : ∀ a ∈ F, a.card = d+2)
    (free : ¬ F.HasHypergraphMatching k) :
    F.card ≤ max (q.choose (d+2)) (star (n+1) (k-1) (d+2)) := by
  have size : d+2 ≤ q-(k-1) := by
    rw [eq, Nat.mul_succ k (d+1)]
    have h := Nat.mul_le_mul_right (d+1) hk
    omega
  obtain ⟨G, same, ug, fg, sh⟩ := shift_free F u free
  obtain ⟨c, p, pos, a, b⟩ := tower hk eq size ls hn G sh ug fg
  rw [← same]
  apply Nat.le_of_mul_le_mul_left _ pos
  refine (combine (by omega) a b).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
    (Nat.mul_le_mul_left _ (le_max_right _ _))

end Erdos1020.Twin
end FileTwinTower

/- Erdos1020General/TwinEndBridge.lean -/
section FileTwinEndBridge
/-! # The uniform LS chord implies the Erdős Matching Conjecture

The tower bounds arbitrary matching-free families after singleton compression.
Here we connect that bound to the exact supremum in Definitions, including
the two extremal constructions, the short ground sets, and rank one.
The only conjectural input is the inequality LSStatement at this same k,r.
-/

namespace Erdos1020
open Finset
namespace Twin
variable {n r k q b : ℕ}

private lemma lower_f (F : Family n) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) : F.card ≤ f n r k := by
  let : DecidablePred (fun F : Family n => ¬ F.HasHypergraphMatching k) :=
    fun _ => Classical.propDecidable _
  unfold f Hypergraph.extremalNumber
  apply le_sup
  rw [mem_filter, mem_powerset]
  exact ⟨fun _ m => in_layer.mpr (u _ m), free⟩

private lemma upper_f (bound : ∀ F : Family n, (∀ a ∈ F, a.card = r) →
    ¬ F.HasHypergraphMatching k → F.card ≤ b) : f n r k ≤ b := by
  let : DecidablePred (fun F : Family n => ¬ F.HasHypergraphMatching k) :=
    fun _ => Classical.propDecidable _
  unfold f Hypergraph.extremalNumber
  refine Finset.sup_le_iff.mpr fun F h => ?_
  rw [mem_filter] at h
  obtain ⟨m, free⟩ := h
  exact bound F (fun _ ha => in_layer.mp (mem_powerset.mp m ha)) free

private lemma block_exists (h : q ≤ n) : ∃ S : Finset (Fin n), S.card = q := by
  obtain ⟨S, _, sz⟩ := exists_subset_card_eq
    (show q ≤ (univ : Finset (Fin n)).card by simpa)
  exact ⟨S, sz⟩

/-- All r-sets inside any block of fewer than kr points. -/
theorem clique_le (h : q ≤ n) (short : q < k*r) : q.choose r ≤ f n r k := by
  obtain ⟨S, sz⟩ := block_exists h
  rw [← sz, ← card_powersetCard]
  apply lower_f _ (fun _ m => (mem_powersetCard.mp m).2)
  rintro ⟨M, sub, count, pair⟩
  have inside : M.biUnion id ⊆ S := by
    intro x hx
    obtain ⟨a, ha, m⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (sub ha)).1 m
  have u (a : Finset (Fin n)) (m : a ∈ M) : (id a).card = r :=
    (mem_powersetCard.mp (sub m)).2
  have t := card_le_card inside
  have dis : (M : Set (Finset (Fin n))).PairwiseDisjoint id := fun _ ha _ hb ne => pair ha hb ne
  rw [card_biUnion dis, sum_const_nat u, count, sz] at t
  omega

/-- All r-sets meeting a fixed (k−1)-set. Count one or more distinct
outside points per matching edge in the complement of the chosen block. -/
theorem star_le (hk : 1 ≤ k) (h : k-1 ≤ n) : star n (k-1) r ≤ f n r k := by
  obtain ⟨S, sz⟩ := block_exists (Nat.sub_le n (k-1))
  have sub : S.powersetCard r ⊆ layer n r := fun _ m =>
    in_layer.mpr (mem_powersetCard.mp m).2
  have eq : (layer n r \ S.powersetCard r).card = star n (k-1) r := by
    rw [card_sdiff_of_subset sub, layer_size, card_powersetCard, sz, star]
  rw [← eq]
  apply lower_f _ (fun _ m => in_layer.mp (mem_sdiff.mp m).1)
  rintro ⟨M, inc, count, pair⟩
  have dis : (M : Set _).PairwiseDisjoint (fun a => a \ S) := by
    intro a ha b hb ne
    exact (pair ha hb ne).mono sdiff_subset sdiff_subset
  have t : k ≤ (Sᶜ).card := calc
    k = ∑ _a ∈ M, 1 := by simp [count]
    _ ≤ ∑ a ∈ M, (a \ S).card := by
      refine sum_le_sum fun a ha => card_pos.mpr (sdiff_nonempty.mpr fun incl => ?_)
      obtain ⟨m, off⟩ := mem_sdiff.mp (inc ha)
      exact off (mem_powersetCard.mpr ⟨incl, in_layer.mp m⟩)
    _ = (M.biUnion fun a => a \ S).card := (card_biUnion dis).symm
    _ ≤ (Sᶜ).card := by
      apply card_le_card
      intro x hx
      obtain ⟨a, _, m⟩ := mem_biUnion.mp hx
      exact mem_compl.mpr (mem_sdiff.mp m).2
  rw [card_compl, Fintype.card_fin, sz] at t
  omega

private lemma rank_one (n k : ℕ) : f n 1 k ≤ k-1 := by
  apply upper_f
  intro F u free
  by_contra! h
  obtain ⟨M, sub, count⟩ := exists_subset_card_eq (show k ≤ F.card by omega)
  apply free
  refine ⟨M, sub, count, ?_⟩
  intro a ha b hb ne
  obtain ⟨x, rfl⟩ := card_eq_one.mp (u a (sub ha))
  obtain ⟨y, rfl⟩ := card_eq_one.mp (u b (sub hb))
  simpa using ne

end Twin
open Twin
variable {n r k : ℕ}

/-- On fewer than kr points the whole layer is feasible, unconditionally. -/
theorem f_of_lt_kr (h : n < k*r) : f n r k = n.choose r := by
  refine le_antisymm (upper_f fun F u _ => ?_) (clique_le le_rfl h)
  rw [← layer_size]
  exact card_le_card fun _ m => in_layer.mpr (u _ m)

/-- Gate 0 bridge. The lower limit in EMCStatement includes n = kr−1. -/
theorem twinEndBridge (hk : 2 ≤ k) (hr : 1 ≤ r) (ls : LSStatement k r) :
    EMCStatement r k := by
  intro n hn
  rw [Nat.mul_comm] at hn
  have kn : k ≤ k*r := by simpa using Nat.mul_le_mul_left k hr
  by_cases short : n < k*r
  · have eq : k*r-1 = n := by omega
    rw [f_of_lt_kr short, emcBound, Nat.mul_comm r k, eq, max_eq_left (Nat.sub_le _ _)]
  have hs : n-k+1 = n-(k-1) := by omega
  rw [emcBound, Nat.mul_comm r k, hs]
  apply le_antisymm
  · cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero => exact (rank_one n k).trans (le_max_of_le_left (by simp))
      | succ d =>
        cases n with
        | zero => omega
        | succ n =>
          exact upper_f (upper hk rfl ls (by omega))
  · exact max_le (clique_le hn (by omega)) (star_le (by omega) (by omega))

/-- Rank one has no nonzero lower-layer star density. The cleared
inequality is automatic and the matching argument above is unconditional. -/
theorem emc_rank_one (hk : 2 ≤ k) : EMCStatement 1 k := by
  apply twinEndBridge hk le_rfl
  simp [LSStatement, Twin.star]

/-- The version with no lower bound on the ground-set size. -/
theorem twinEndAll (hk : 2 ≤ k) (hr : 1 ≤ r) (ls : LSStatement k r) (n : ℕ) :
    f n r k = if n < k*r then n.choose r else emcBound n r k := by
  split
  · exact f_of_lt_kr (by assumption)
  · exact twinEndBridge hk hr ls n (by rw [Nat.mul_comm]; omega)

end Erdos1020
end FileTwinEndBridge
