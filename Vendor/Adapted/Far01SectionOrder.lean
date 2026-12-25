module

public import Vendor.Erdos1020General.Group14LayerTest
public import Vendor.Erdos1020General.ChordOutside

@[expose] public section

/- Adapted from Rasmus Hjulskov, v2.0.0, MIT. See Vendor/README.md.
The scalar table and inequalities are checked in the kernel. -/

/- Erdos1020General/SectionOrder.lean -/
section SrcSectionOrder
/-! Disjoint samples of possibly unequal sizes from a subpopulation.
An ordered function of the first sample has nonpositive covariance with
an ordered function of the second. The first need only be ordered locally. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n r t u : ℕ} {S : Row n} {f g : Row n → ℝ} {a : Fin n}

theorem Decreasing.average (d : Decreasing g) (ht : 1 ≤ t) :
    Decreasing (nested t g) := by
  intro X i j lt hj hi
  have off : i ∉ X.erase j := fun h => hi (mem_of_mem_erase h)
  conv_lhs => rw [← insert_erase hj]
  unfold nested
  rw [avg_insert _ j (notMem_erase _ _) _ ht, avg_insert _ i off _ ht]
  apply add_le_add_left
  refine mul_le_mul_of_nonneg_left (avg_mono ?_) (by positivity)
  intro Y hY
  have sub := (mem_powersetCard.mp hY).1
  exact d.compare lt (fun h => off (sub h)) (fun h => notMem_erase _ _ (sub h))

namespace Ordered.Sections

theorem away (ht : 1 ≤ t) (room : r+t ≤ S.card) (hf : Left S f) (hg : Decreasing g) :
    dot (layer r S) f (K t S g) ≤ avg (layer r S) f * avg (layer t S) g := by
  have ne : (layer r S).Nonempty := powersetCard_nonempty.mpr (by omega)
  have h := positive S r (by omega) _ _ hf (left_compl S (hg.average ht))
  simp_rw [mul_sub,mul_one] at h
  unfold nested at h
  rw [avg_sub, avg_const ne, avg_disj_marginal _ _ _ room, avg_sub] at h
  unfold dot K
  linarith only [h]

theorem through (ht : 1 ≤ t) (room : r+t ≤ S.card) (off : a ∉ S)
    (hf : Decreasing f) (hg : Decreasing g) :
    dot (layer r S) (fun Z => f (insert a Z)) (K t S g) ≤
      avg (layer r S) (fun Z => f (insert a Z)) * avg (layer t S) g := by
  have h : Left univ f := fun _ _ _ _ lt _ _ => hf.compare lt
  exact away ht room (h.insertFirst (subset_univ _) (mem_univ _) off) hg

theorem shorten_right (room : r+t ≤ S.card) (hu : u ≤ t) (f g : Row n → ℝ) :
    dot (layer r S) f (K t S (nested u g)) = dot (layer r S) f (K u S g) := by
  refine avg_congr fun X hx => congrArg (f X * ·) ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  exact avg_inc_marginal (by rw [card_sdiff_of_subset sub,sz]; omega :
    t ≤ (S \ X).card) hu g

theorem shorten_left (room : r+t ≤ S.card) (hu : u ≤ r) (f g : Row n → ℝ) :
    dot (layer r S) (nested u f) (K t S g) = dot (layer u S) f (K t S g) := by
  rw [comm _ (nested u f),dotK,comm _ _ g]
  rw [shorten_right (by omega : t+r ≤ S.card) hu,comm _ g,dotK,comm]

theorem shorten_both (room : r+r ≤ S.card) (hu : u ≤ r) (f g : Row n → ℝ) :
    dot (layer r S) (nested u f) (K r S (nested u g)) =
      dot (layer u S) f (K u S g) := by
  rw [shorten_left room hu,shorten_right (by omega : u+r ≤ S.card) hu]

theorem correlation (ht : 1 ≤ t) (room : t+t ≤ S.card) (off : a ∉ S)
    (hf : Decreasing f) (hg : Decreasing g) (c : ℝ) (hc : 0 ≤ c) :
    let F := fun Z => f (insert a Z)
    0 ≤ (avg (layer t S) g * avg (layer (t-1) S) F -
      dot (layer t S) (nested (t-1) F) (K t S g)) / c := by
  dsimp only
  rw [shorten_left room (Nat.sub_le t 1),mul_comm]
  exact div_nonneg (sub_nonneg.mpr (through ht (by omega) off hf hg)) hc


end Ordered.Sections
end Erdos1020.Slice
end
end SrcSectionOrder

/- Erdos1020General/SectionSplit.lean -/
section SrcSectionSplit
/-! Split two disjoint rows at a distinguished label. The correction for
the through section appears twice when both ranks agree. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n r t u : ℕ} {S X : Row n} {a : Fin n}

def part (a : Fin n) (f : Row n → ℝ) (Z : Row n) := f (insert a Z)

theorem K_in (ha : a ∉ S) (f : Row n → ℝ) (t : ℕ) (X : Row n) :
    K t (insert a S) f (insert a X) = K t S f X := by
  have e : insert a S \ insert a X = S \ X := by
    ext x
    by_cases h : x = a
    · simp [h,ha]
    simp [h]
  rw [K,e,K]

theorem K_out (ha : a ∉ S) (f : Row n → ℝ) (ht : 1 ≤ t) (hx : X ∈ layer r S) :
    let q := (t:ℝ) / (S.card+1-(r:ℝ))
    K t (insert a S) f X = q * K (t-1) S (part a f) X + (1-q) * K t S f X := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have off : a ∉ X := fun h => ha (sub h)
  have e : insert a S \ X = insert a (S \ X) := by
    ext x
    by_cases h : x = a
    · simp [h,off]
    simp [h]
  have no : a ∉ S \ X := fun h => ha (mem_sdiff.mp h).1
  dsimp only [K,part]
  rw [e,avg_insert _ a no t ht,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sz,
    show (S.card:ℝ) - r + 1 = S.card+1-(r:ℝ) by ring]
  rfl

theorem section_dot (ha : a ∉ S) (f g : Row n → ℝ) (hr : 1 ≤ r)
    (ht : 1 ≤ t) (room : r ≤ S.card) :
    let p := (r:ℝ) / (S.card+1)
    let q := (t:ℝ) / (S.card+1)
    dot (layer r (insert a S)) f (K t (insert a S) g) =
      p * dot (layer (r-1) S) (part a f) (K t S g) +
      q * dot (layer r S) f (K (t-1) S (part a g)) +
      (1-p-q) * dot (layer r S) f (K t S g) := by
  let c := (t:ℝ) / (S.card+1-(r:ℝ))
  have ineq : (S.card:ℝ) + 1 - r > 0 := by
    have rr : (r:ℝ) ≤ S.card := by exact_mod_cast room
    linarith only [rr]
  have e : (1 - (r:ℝ)/(S.card+1)) * c = (t:ℝ)/(S.card+1) := by
    unfold c
    field_simp
  have l : dot (layer r S) f (K t (insert a S) g) =
      c * dot (layer r S) f (K (t-1) S (part a g)) +
        (1-c) * dot (layer r S) f (K t S g) := by
    unfold dot
    rw [← avg_mul_left,← avg_mul_left,← avg_add]
    refine avg_congr fun X hx => ?_
    rw [K_out ha _ ht hx]
    dsimp only [c]
    ring
  dsimp only
  unfold dot at l ⊢
  rw [avg_insert S a ha r hr,l]
  simp_rw [K_in ha]
  unfold part at *
  rw [← e]
  ring

theorem joint_section (ha : a ∉ S) (f : Row n → ℝ) (ht : 1 ≤ t)
    (hu : t ≤ r) (room : r+r ≤ (insert a S).card) :
    let p := (t:ℝ) / (S.card+1)
    dot (layer r (insert a S)) (nested t f) (K r (insert a S) (nested t f)) =
      (1-2*p) * dot (layer t S) f (K t S f) +
      2*p * dot (layer (t-1) S) (part a f) (K t S f) := by
  dsimp only
  rw [shorten_both room hu,section_dot ha f f ht ht
    (by rw [card_insert_of_notMem ha] at room; omega)]
  rw [comm _ f (K (t-1) S _),dotK,comm _ _ (part a f)]
  ring

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionSplit

/- Erdos1020General/SectionLink.lean -/
section SrcSectionLink
/-! On deleting a supported lower row, keep the full link of the
largest remaining label. The matching test uses the original lower
row, while the insertion test follows by shifting. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n q k r : ℕ} {a : Fin n} {Y Z : Row n} {G : Family n} {H : Row n → ℝ}

def link (a : Fin n) (G : Family n) : Family n :=
  univ.filter fun Z => a ∉ Z ∧ insert a Z ∈ G

theorem mem_link : Z ∈ link a G ↔ a ∉ Z ∧ insert a Z ∈ G := by simp [link]

theorem uniform_link (ug : ∀ X ∈ G, X.card = r) :
    ∀ Z ∈ link a G, Z.card = r-1 := by
  intro Z hz
  obtain ⟨off,hg⟩ := mem_link.mp hz
  rw [← ug _ hg,card_insert_of_notMem off,Nat.add_sub_cancel]

theorem restrict_link (hk : 1 ≤ k) (p : Pair (k+1) r G H) (hy : 0 < H Y)
    (out : a ∉ Y) (last : ∀ i ∉ insert a Y, i < a) {e : Fin q ↪o Fin n}
    (im : univ.map e.toEmbedding = (insert a Y)ᶜ) :
    restrict e (link a G) ⊆ Twin.eligible k r (restrict e G) := by
  classical
  have off (A : Row q) : Disjoint (insert a Y) (A.map e.toEmbedding) := by
    rw [← subset_compl_iff_disjoint_left, ← im, map_subset_map]
    exact subset_univ _
  have none (A : Row q) := (disjoint_insert_left.mp (off A)).1
  intro A h
  have ha := mem_restrict.mp h
  have inG := (mem_link.mp ha).2
  obtain ⟨_,_,free⟩ := mem_filter.mp (p.support Y hy)
  refine mem_filter.mpr ⟨Twin.in_layer.mpr ?_, ?_, ?_⟩
  · simpa using uniform_link p.uniform _ ha
  · intro j no
    have le : e j < a := last _ fun h =>
      disjoint_left.mp (off {j}) h ((mem_map' e.toEmbedding).mpr (mem_singleton_self j))
    have no' : e j ∉ A.map e.toEmbedding := fun h => no ((mem_map' e.toEmbedding).mp h)
    rw [mem_restrict,map_insert]
    have s := p.shifted _ _ le _ inG (mem_insert_self _ _) (by simp [le.ne,no'])
    rwa [erase_insert (none A)] at s
  rintro ⟨M,inc,sz,ds⟩
  apply free
  rw [Nat.add_sub_cancel,← Nat.sub_add_cancel hk]
  have dis : Disjoint (insert a (A.map e.toEmbedding)) Y :=
    disjoint_insert_left.mpr ⟨out,(disjoint_insert_left.mp (off A)).2.symm⟩
  apply Rigidity.matching_insert (mem_filter.mpr ⟨inG,dis⟩) (insert_nonempty _ _)
  refine ⟨M.image (map e.toEmbedding), ?_,
    by rw [card_image_of_injective _ (map_injective _),sz], ?_⟩
  · intro W hw
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hw
    obtain ⟨g,d⟩ := mem_filter.mp (inc hb)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_restrict.mp g,
      (disjoint_insert_left.mp (off B)).2.symm⟩,
      disjoint_insert_right.mpr ⟨none B,(disjoint_map _).mpr d⟩⟩
  intro x hx y hy ne
  obtain ⟨C,c,rfl⟩ := mem_image.mp hx
  obtain ⟨D,d,rfl⟩ := mem_image.mp hy
  exact (disjoint_map _).mpr (ds c d fun h => ne (congrArg _ h))

theorem full_link (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) (hy : 0 < H Y)
    (out : a ∉ Y) (last : ∀ i ∉ insert a Y, i < a) :
    Score k r (K r univ (ind G) (insert a Y))
      (K (r-1) univ (part a (ind G)) (insert a Y)) ≤ upWeight k r := by
  have sz : (insert a Y)ᶜ.card = k*r-1 := by
    rw [card_compl,Fintype.card_fin,p.uniform _ (p.insert hy out),(off_size hk hr pop).1]
  let e := (insert a Y)ᶜ.orderEmbOfFin sz
  have im : univ.map e.toEmbedding = (insert a Y)ᶜ := map_orderEmbOfFin_univ _ _
  have sub := restrict_link (by omega : 1 ≤ k) p hy out last im
  have eq : K (r-1) univ (part a (ind G)) (insert a Y) =
      K (r-1) univ (ind (link a G)) (insert a Y) := by
    refine avg_congr fun X hx => ?_
    have no : a ∉ X := fun ha => (mem_sdiff.mp ((mem_powersetCard.mp hx).1 ha)).2
      (mem_insert_self _ _)
    simp [part,ind,mem_link,no]
  rw [eq,← density_restrict im p.uniform,← density_restrict im (uniform_link p.uniform)]
  apply comparison hk hr
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sub)) _)
    (ls _ (restrict_shifted e p.shifted) (restrict_uniform e p.uniform))

def delta (a : Fin n) (G : Family n) (H : Row n → ℝ) (Z : Row n) :=
  part a (ind G) Z - H Z

theorem K_erase (a : Fin n) (Y : Row n) (t : ℕ) (f : Row n → ℝ) :
    K t univ f (insert a Y) = K t (univ.erase a) f Y := by
  have e : (univ : Row n) \ insert a Y = univ.erase a \ Y := by
    ext x
    simp
  rw [K,e,K]

theorem retained (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) (hy : 0 < H Y)
    (out : a ∉ Y) (last : ∀ i ∉ insert a Y, i < a) :
    lowWeight k r / (rate n r * lowWeight (k+1) r) *
        K (r-1) (univ.erase a) (delta a G H) Y ≤
      slack k r G H (insert a Y) := by
  have size : r ≤ (insert a Y)ᶜ.card := by
    rw [card_compl,Fintype.card_fin,p.uniform _ (p.insert hy out),(off_size hk hr pop).1]
    exact (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have h := full_link hk hr pop ls p hy out last
  have pos := mul_pos (rate_pos hr (off_size hk hr pop).2.1) (low_pos (by omega : 2 ≤ k+1) hr)
  rw [slack,K_test size,← K_erase,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ pos.le
  unfold Score K at h ⊢
  unfold delta
  rw [avg_sub]
  linarith only [h]


end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionLink

/- Erdos1020General/SectionAway.lean -/
section SrcSectionAway
/-! Conditional expectation on inserting the exceptional label. The
identity below separates the missing lower mass from both true sections. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y Z : Row n} {G : Family n} {H : Row n → ℝ}

def R (r : ℕ) := ((r-1:ℕ) : ℝ) / r
def liftPart (r : ℕ) (a : Fin n) (H : Row n → ℝ) := nested (r-1-1) (part a H)
def den (n k r : ℕ) := rate n r * lowWeight (k+1) r

theorem den_pos (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    0 < den n k r :=
  mul_pos (rate_pos hr (off_size hk hr pop).2.1) (low_pos (by omega : 2 ≤ k+1) hr)

theorem part_test (k : ℕ) (hr : 2 ≤ r) (G : Family n) (H : Row n → ℝ)
    (hz : Z ∈ layer (r-1) (univ.erase a)) :
    part a (upperTest k r G H) Z =
      (1-lowWeight k r * R r) * H Z + lowWeight k r * R r * liftPart r a H Z +
        upWeight k r * delta a G H Z := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hz
  have off : a ∉ Z := fun h => notMem_erase _ _ (sub h)
  have he : avg (layer (r-1) Z) H = H Z := by
    rw [← sz, layer, powersetCard_self, avg,sum_singleton,card_singleton,Nat.cast_one,div_one]
  have e : (Z.card:ℝ)+1 = r := by exact_mod_cast (by omega : Z.card+1=r)
  unfold part upperTest blend nested
  rw [avg_insert Z a off _ (by omega),he,e]
  unfold delta liftPart nested part upWeight R
  ring

theorem K_part (k : ℕ) (hr : 2 ≤ r) (G : Family n) (H : Row n → ℝ)
    (a : Fin n) (Y : Row n) :
    let S := univ.erase a
    K (r-1) S (part a (upperTest k r G H)) Y =
      (1-lowWeight k r * R r) * K (r-1) S H Y +
        lowWeight k r * R r * K (r-1) S (liftPart r a H) Y +
        upWeight k r * K (r-1) S (delta a G H) Y := by
  dsimp only [K]
  rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_add]
  refine avg_congr fun Z hz => part_test k hr _ _ ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hz
  exact mem_powersetCard.mpr ⟨sub.trans sdiff_subset,sz⟩

theorem split_K (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (hy : Y.card = r-1) (out : a ∉ Y) (f : Row n → ℝ) :
    K r univ f Y = (1/(k:ℝ)) * K (r-1) (univ.erase a) (part a f) Y +
      (1-1/(k:ℝ)) * K r univ f (insert a Y) := by
  have hx : Y ∈ layer (r-1) (univ.erase a) :=
    mem_powersetCard.mpr ⟨fun i hi => mem_erase.mpr
      ⟨by rintro rfl; exact out hi,mem_univ _⟩,hy⟩
  have d := K_out (notMem_erase a univ) f (by omega : 1 ≤ r) hx
  have he : ((univ.erase a).card:ℝ)+1-((r-1:ℕ):ℝ) = (k:ℝ)*r := by
    refine sub_eq_iff_eq_add.mpr ?_
    have nt : (univ.erase a).card+1 = k*r + (r-1) := by
      rw [card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,pop,Nat.succ_mul]
      have : 1 ≤ k*r := by nlinarith
      omega
    exact_mod_cast nt
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  dsimp only at d
  rw [insert_erase (mem_univ _),he,show (r:ℝ)/(k*r:ℝ) = 1/(k:ℝ) by field_simp] at d
  rw [K_erase]
  exact d

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionAway

/- Erdos1020General/SectionLocal.lean -/
section SrcSectionLocal
/-! Two estimates for the average slack over extensions of a lower row.
Algebra is performed before dividing by the common positive denominator. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def value (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  upWeight k r - K r univ (upperTest k r G H) X

theorem value_eq (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (G : Family n) (H : Row n → ℝ) (X : Row n) :
    den n k r * slack k r G H X = value k r G H X :=
  mul_div_cancel₀ _ (den_pos hk hr pop).ne'

theorem extension (room : 1+r ≤ Yᶜ.card) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    extend Y (value k r G H) = value k r G H Y := by
  have ne : (layer 1 Yᶜ).Nonempty := powersetCard_nonempty.mpr (by omega)
  unfold value
  rw [← extend_K room]
  unfold extend
  rw [avg_sub,avg_const ne]

theorem through_lower (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) (hy : 0 < H Y) :
    1/(k:ℝ) * (upWeight k r - K (r-1) univ H Y) ≤ extend Y (value k r G H) := by
  have room := (p.off_size_lower hk hr pop hy).2
  have h := p.off_lower hk hr pop ls Y hy
  rw [extension room, value,K_test (by omega : r ≤ Yᶜ.card)]
  unfold LowerBound at h
  linarith only [h]

theorem paid (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) (hy : 0 < H Y)
    (out : a ∉ Y) (last : ∀ i ∉ insert a Y, i < a) :
    lowWeight k r * K (r-1) (univ.erase a) (delta a G H) Y ≤ value k r G H (insert a Y) := by
  rw [← value_eq hk hr pop]
  have h := retained hk hr pop ls p hy out last
  rw [div_mul_eq_mul_div] at h
  exact (div_le_iff₀' (den_pos hk hr pop)).mp h

theorem saved {B x U D : ℝ} (hb : 0 < B) (h1 : B ≤ 1) (hx : 0 ≤ x)
    (h : B*D ≤ U) :
    (1-x/B)*U ≤ (1-x)*U - x*((1-B)*D) := by
  apply (mul_le_mul_iff_right₀ hb).mp
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hx (sub_nonneg.mpr h1))]

def penalty (k r : ℕ) (a : Fin n) (H : Row n → ℝ) (Y : Row n) :=
  (1-lowWeight k r * R r) * K (r-1) (univ.erase a) H Y +
    lowWeight k r * R r * K (r-1) (univ.erase a) (liftPart r a H) Y

theorem away_lower (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) (hy : 0 < H Y)
    (out : a ∉ Y) (last : ∀ i ∉ insert a Y, i < a) :
    (1-1/(k:ℝ)/lowWeight k r) * value k r G H (insert a Y) +
      (1/(k:ℝ)) * (upWeight k r - penalty k r a H Y) ≤ extend Y (value k r G H) := by
  have card := p.pos_uniform Y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  have pay := paid hk hr pop ls p hy out last
  have le : lowWeight k r ≤ 1 := sub_nonneg.mp (up_nonneg hk hr)
  have h := saved (low_pos hk hr) le (by positivity : 0 ≤ 1/(k:ℝ)) pay
  rw [extension (p.off_size_lower hk hr pop hy).2]
  unfold value at h ⊢
  rw [split_K hk hr pop card out,K_part k hr]
  unfold penalty
  unfold upWeight at h ⊢
  linarith only [h]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionLocal

/- Erdos1020General/SectionCompare.lean -/
section SrcSectionCompare
/-! Average the through section. Shortening a disjoint sample transfers
the value test to the lifted lower link without a correlation error. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

abbrev ground (a : Fin n) : Row n := univ.erase a
def Final (a : Fin n) := ∀ i, i ≠ a → i < a
theorem Final.last (ha : Final a) (Y : Row n) : ∀ i ∉ insert a Y, i < a :=
  fun i hi => ha i (fun h => hi (h.symm ▸ mem_insert_self _ _))

theorem lifted (ha : Final a) (hr : 2 ≤ r) (p : Pair k r G H)
    (hy : Y ∈ layer (r-1) (ground a)) :
    0 ≤ liftPart r a H Y ∧ liftPart r a H Y ≤ H Y := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have off : a ∉ Y := fun h => notMem_erase _ _ (sub h)
  have ne : (layer (r-1-1) Y).Nonempty := powersetCard_nonempty.mpr (by omega)
  refine ⟨div_nonneg (sum_nonneg fun X _ => (p.range _).1) (Nat.cast_nonneg _),?_⟩
  rw [← avg_const ne (H Y)]
  refine avg_mono fun Z hz => ?_
  obtain ⟨zy,zc⟩ := mem_powersetCard.mp hz
  obtain ⟨i,hi,iz,e⟩ := Traces.one_more zy (by omega)
  have ia : i ≠ a := by rintro rfl; exact off hi
  rw [← e]
  exact p.dec.compare (ha _ ia) iz (fun h => off (zy h))

theorem short_value (room : 2*r ≤ n) (k : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    dot (layer (r-1) (ground a)) (liftPart r a H) (part a (value k r G H)) =
    dot (layer (r-1-1) (ground a)) (part a H) (part a (value k r G H)) := by
  have cap : r-1+r ≤ (ground a).card := by
    rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  have c := shorten_left cap (Nat.sub_le (r-1) 1) (part a H) (upperTest k r G H)
  have h := avg_inc_marginal (by omega : r-1 ≤ (ground a).card) (Nat.sub_le _ 1) (part a H)
  have id : part a (value k r G H) =
      fun Y => upWeight k r - K r (ground a) (upperTest k r G H) Y := by
    ext Y
    rw [part,value,K_erase]
  rw [id]
  unfold dot liftPart
  simp_rw [mul_sub,avg_sub,avg_mul_right]
  exact congrArg₂ (· - ·) (congrArg (· * upWeight k r) h) c

theorem transfer (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    dot (layer (r-1-1) (ground a)) (part a H) (part a (value k r G H)) ≤
      dot (layer (r-1) (ground a)) H (part a (value k r G H)) := by
  rw [← short_value (off_size hk hr pop).2.2]
  refine avg_mono fun Y hy => ?_
  obtain ⟨lo,le⟩ := lifted ha hr p hy
  by_cases h : 0 < H Y
  · have off : a ∉ Y := fun hh => notMem_erase _ _ ((mem_powersetCard.mp hy).1 hh)
    exact mul_le_mul_of_nonneg_right le
      (sub_nonneg.mpr (p.off_upper hk hr pop ls (p.insert h off)).1)
  have z := le_antisymm (le_of_not_gt h) (p.range Y).1
  rw [le_antisymm (le.trans z.le) lo,z]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionCompare

/- Erdos1020General/SectionBase.lean -/
section SrcSectionBase
/-! The two lower-row contributions to the first mixed moment. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def offMean (r : ℕ) (a : Fin n) (H : Row n → ℝ) :=
  avg (layer (r-1) (ground a)) H
def lastMean (r : ℕ) (a : Fin n) (H : Row n → ℝ) :=
  avg (layer (r-1-1) (ground a)) (part a H)
def c00 (r : ℕ) (a : Fin n) (H : Row n → ℝ) :=
  dot (layer (r-1) (ground a)) H (K (r-1) (ground a) H)
def c01 (r : ℕ) (a : Fin n) (H : Row n → ℝ) :=
  dot (layer (r-1-1) (ground a)) (part a H) (K (r-1) (ground a) H)

theorem sub_room (a : Fin n) (h : 2*r ≤ n) : r-1+(r-1) ≤ (ground a).card := by
  rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega

theorem c01_le (a : Fin n) (hr : 2 ≤ r) (room : 2*r ≤ n) (p : Pair k r G H) :
    c01 r a H ≤ lastMean r a H * offMean r a H := by
  have cap := sub_room a room
  exact through (by omega : 1 ≤ r-1) (by omega : r-1-1+(r-1) ≤ (ground a).card)
    (notMem_erase _ _) p.dec p.dec

theorem off_penalty (a : Fin n) (room : 2*r ≤ n) (k : ℕ) (H : Row n → ℝ) :
    dot (layer (r-1) (ground a)) H (penalty k r a H) =
      (1-lowWeight k r * R r) * c00 r a H + lowWeight k r * R r * c01 r a H := by
  have e : dot (layer (r-1) (ground a)) H
      (K (r-1) (ground a) (liftPart r a H)) = c01 r a H := by
    rw [liftPart,shorten_right (sub_room a room) (Nat.sub_le _ _),comm,dotK,comm]
    rfl
  unfold penalty
  rw [← e,c00]
  unfold dot
  simp_rw [mul_add,mul_left_comm (H _),avg_add,avg_mul_left]

theorem last_pay (a : Fin n) (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    1/(k:ℝ) * (upWeight k r * lastMean r a H - c01 r a H) ≤
      dot (layer (r-1-1) (ground a)) (part a H) (part a (value k r G H)) := by
  unfold lastMean c01 dot
  rw [← avg_mul_left,← avg_sub,← avg_mul_left]
  refine avg_mono fun Y _ => ?_
  by_cases h : 0 < H (insert a Y)
  · have s := through_lower hk hr pop ls p h
    rw [extension (p.off_size_lower hk hr pop h).2,K_erase] at s
    unfold part ground
    linarith only [mul_le_mul_of_nonneg_left s h.le]
  have z := le_antisymm (le_of_not_gt h) (p.range _).1
  simp [part,z]

theorem off_pay (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    (1-1/(k:ℝ)/lowWeight k r) *
        dot (layer (r-1-1) (ground a)) (part a H) (part a (value k r G H)) +
      (1/(k:ℝ)) * (upWeight k r * offMean r a H -
        ((1-lowWeight k r * R r) * c00 r a H + lowWeight k r * R r * c01 r a H)) ≤
      dot (layer (r-1) (ground a)) H (value k r G H) := by
  have le : 1/(k:ℝ) ≤ lowWeight k r := point_share hk hr
  have pos := sub_nonneg.mpr ((div_le_one (low_pos hk hr)).mpr le)
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (transfer hk hr pop ha ls p) pos) _)
  rw [← off_penalty a (off_size hk hr pop).2.2]
  unfold dot offMean
  rw [← avg_mul_left,← avg_mul_left,← avg_sub,← avg_mul_left,← avg_add]
  refine avg_mono fun Y hy => ?_
  by_cases h : 0 < H Y
  · have out : a ∉ Y := fun e => notMem_erase _ _ ((mem_powersetCard.mp hy).1 e)
    have s := away_lower hk hr pop ls p h out (ha.last Y)
    rw [extension (p.off_size_lower hk hr pop h).2] at s
    unfold part
    linarith only [mul_le_mul_of_nonneg_left s h.le]
  have z := le_antisymm (le_of_not_gt h) (p.range _).1
  simp [z]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionBase

/- Erdos1020General/SectionLower.lean -/
section SrcSectionLower
/-! A lower bound for the mixed moment of deletion and slack using
the full last link. We keep the disjoint correlation in the answer. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def factor (k r : ℕ) := 1 + (1/(k:ℝ)) * R r
def kept (k r : ℕ) := factor k r - 1/(k:ℝ)/lowWeight k r

theorem share (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    factor k r * (((r-1:ℕ):ℝ)/n) = 1/(k:ℝ) * R r := by
  have nt : (n:ℝ) = (k:ℝ)*r + ((r-1:ℕ):ℝ) := by
    exact_mod_cast (by rw [pop,Nat.succ_mul]; omega : n = k*r+(r-1))
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [nt,factor,R]
  field_simp

theorem split_avg (a : Fin n) (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (f : Row n → ℝ) :
    factor k r * mean (r-1) f = offMean r a f + 1/(k:ℝ)*R r * lastMean r a f := by
  have e := avg_insert (ground a) a (notMem_erase _ _) (r-1) (by omega) f
  have size : ((ground a).card:ℝ)+1 = n := by
    have := (off_size hk hr pop).2.1
    exact_mod_cast (by rw [ground, card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]; omega : (ground a).card+1 = n)
  rw [size,show insert a (ground a) = univ from insert_erase (mem_univ _)] at e
  rw [mean,space,e,mul_add,← mul_assoc,share hk hr pop,← mul_assoc]
  have v : factor k r * (1 - ((r-1:ℕ):ℝ) / n) = 1 := by
    rw [mul_sub,mul_one,share hk hr pop,factor]; ring
  rw [v,one_mul,add_comm]
  rfl

theorem mixed (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (G : Family n) (H : Row n → ℝ) :
    den n k r * ip r (nested (r-1) H) (slack k r G H) =
      mean (r-1) (fun Y => H Y * value k r G H Y) := by
  have hn := (off_size hk hr pop).2.2
  have e : den n k r * ip r (nested (r-1) H) (slack k r G H) =
      ip r (nested (r-1) H) (value k r G H) := by
    unfold ip dot
    rw [← avg_mul_left]
    exact avg_congr fun X _ => by rw [mul_left_comm,value_eq hk hr pop]
  rw [e,adj_extend (by omega) (by omega)]
  refine avg_congr fun Y hy => ?_
  have card := (mem_powersetCard.mp hy).2
  dsimp only
  rw [extension (by rw [card_compl,Fintype.card_fin,card]; omega : 1+r ≤ Yᶜ.card)]

theorem full_lower (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    1/(k:ℝ) * (upWeight k r * (offMean r a H + kept k r * lastMean r a H) -
      (1-lowWeight k r * R r) * c00 r a H -
      (lowWeight k r * R r + kept k r) * c01 r a H) ≤
    factor k r * (den n k r * ip r (nested (r-1) H) (slack k r G H)) := by
  have le : 1/(k:ℝ) ≤ lowWeight k r := point_share hk hr
  have kp : 0 ≤ kept k r := by
    have pr : 0 ≤ 1/(k:ℝ) * R r := by unfold R; positivity
    unfold kept factor
    linarith only [pr,(div_le_one (low_pos hk hr)).mpr le]
  have last := mul_le_mul_of_nonneg_left (last_pay a hk hr pop ls p) kp
  have h := off_pay hk hr pop ha ls p
  rw [mixed hk hr pop,split_avg a hk hr pop]
  simp only [offMean,lastMean,c00,c01,dot,part,kept,factor] at last h ⊢
  unfold part at last ⊢
  linarith only [last,h]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionLower

/- Erdos1020General/SectionCross.lean -/
section SrcSectionCross
/-! Express the two disjoint correlations in the same normalization
as the mixed moment, and bound the mean on the last section. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

theorem joint_lower (a : Fin n) (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (H : Row n → ℝ) :
    factor k r * ip r (nested (r-1) H) (K r univ (nested (r-1) H)) =
      (1-1/(k:ℝ)*R r)*c00 r a H + 2*(1/(k:ℝ)*R r)*c01 r a H := by
  have room := (off_size hk hr pop).2.2
  have all : insert a (ground a) = univ := insert_erase (mem_univ _)
  have size : ((ground a).card:ℝ)+1 = n := by
    exact_mod_cast (by rw [ground, card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]; omega : (ground a).card+1 = n)
  have h := joint_section (show a ∉ ground a from notMem_erase _ _) H
    (by omega : 1 ≤ r-1) (Nat.sub_le r 1) (by rw [all,card_univ,Fintype.card_fin]; omega)
  dsimp only at h
  rw [all,size] at h
  rw [ip,space,h]
  unfold c00 c01
  generalize hp : ((r-1:ℕ):ℝ)/(n:ℝ) = p
  have s := share hk hr pop
  rw [hp] at s
  rw [mul_add,← mul_assoc,← mul_assoc]
  have e : factor k r * (1-2*p) = 1 - 1/(k:ℝ)*R r := by
    rw [mul_sub,mul_one,mul_left_comm,s,factor]; ring
  rw [e,mul_left_comm (factor k r) 2,s]

theorem last_le (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ha : Final a) (p : Pair (k+1) r G H) :
    0 ≤ lastMean r a H ∧ lastMean r a H ≤ mean (r-1) H ∧
      mean (r-1) H ≤ offMean r a H := by
  have cap := sub_room a (off_size hk hr pop).2.2
  have le : lastMean r a H ≤ offMean r a H := by
    unfold lastMean
    rw [← avg_inc_marginal (by omega : r-1 ≤ (ground a).card) (Nat.sub_le _ 1)]
    exact avg_mono fun Y hy => (lifted ha hr p hy).2
  have eq := split_avg a hk hr pop H
  have ps : 0 ≤ 1/(k:ℝ)*R r := by unfold R; positivity
  have pos : 0 < factor k r := add_pos_of_pos_of_nonneg one_pos ps
  refine ⟨div_nonneg (sum_nonneg fun X _ => (p.range _).1) (Nat.cast_nonneg _),?_,?_⟩
  · apply (mul_le_mul_iff_right₀ pos).mp
    unfold factor at eq ⊢
    linarith only [eq,le]
  · apply (mul_le_mul_iff_right₀ pos).mp
    unfold factor at eq ⊢
    linarith only [eq,mul_le_mul_of_nonneg_left le ps]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionCross

/- Erdos1020General/SectionBalance.lean -/
section SrcSectionBalance
/-! Eliminate the disjoint self-product of the off section. The remaining
term has a favorable sign and can be kept for a sharper estimate. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def theta (k r : ℕ) := (1-lowWeight k r * R r)/(1-1/(k:ℝ)*R r)
def beta (k r : ℕ) := lowWeight k r * R r + kept k r - 2*(1/(k:ℝ)*R r)*theta k r

theorem divisor (hk : 2 ≤ k) (r : ℕ) : 0 < 1-1/(k:ℝ)*R r := by
  have kp : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have le : R r ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast Nat.sub_le r 1) (Nat.cast_nonneg _)
  have lt : 1/(k:ℝ) < 1 := (div_lt_one (by linarith)).mpr kp
  exact sub_pos.mpr ((mul_le_of_le_one_right (by positivity) le).trans_lt lt)

theorem beta_nonneg (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 ≤ beta k r := by
  have h := divisor hk r
  have b := low_pos hk hr
  have e : beta k r = (1-1/(k:ℝ)/lowWeight k r) *
      (1+R r*lowWeight k r*factor k r/(1-1/(k:ℝ)*R r)) := by
    unfold beta kept theta factor
    generalize 1/(k:ℝ) = x at h ⊢
    generalize eq : 1-x*R r = t at h ⊢
    field_simp
    rw [← eq]
    ring
  rw [e]
  have hr' : 0 ≤ R r := by unfold R; positivity
  have hf : 0 ≤ factor k r := by unfold factor; positivity
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one b).mpr (point_share hk hr))) (by positivity)

theorem eliminate {x B q W h g p a b : ℝ} (pos : 0 < 1-x*q)
    (first : (1+x*q)*h = g + x*q*p)
    (second : (1+x*q)*W = (1-x*q)*a + 2*(x*q)*b) :
    let A := 1-B
    let s := 1+x*q-x/B
    let t := (1-B*q)/(1-x*q)
    let d := B*q+s-2*(x*q)*t
    A*(g+s*p)-(1-B*q)*a-(B*q+s)*b =
      (1+x*q)*(A*h-t*W)+A*(1-x/B)*p-d*b := by
  dsimp only
  have l := congrArg (fun v => (1-B)*v) first
  have w := congrArg (fun v => ((1-B*q)/(1-x*q))*v) second
  rw [mul_add,← mul_assoc _ (1-x*q) a,div_mul_cancel₀ _ pos.ne'] at w
  linarith only [l,w]

theorem balance (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    let W := nested (r-1) H
    let h := mean (r-1) H
    let A := upWeight k r
    1/(k:ℝ) * (factor k r * (A*h - theta k r * ip r W (K r univ W)) +
      A*(1-1/(k:ℝ)/lowWeight k r)*lastMean r a H - beta k r*c01 r a H) ≤
    factor k r * (den n k r * ip r W (slack k r G H)) := by
  have h := full_lower hk hr pop ha ls p
  have e := eliminate (B := lowWeight k r) (divisor hk r)
    (split_avg a hk hr pop H) (joint_lower a hk hr pop H)
  dsimp only [upWeight,kept,factor] at h e
  rw [e] at h
  exact h

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionBalance
