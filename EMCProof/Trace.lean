module

public import EMCProof.Weighted
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
The full weighted interpolation. A matching in the upper closure
selects distinct witnesses because the chosen witnesses are nonempty.
The parameter of interpolation is independent of the nonnegative weight.
-/
open Finset Erdos1020 Erdos1020.Twin
open scoped FinsetFamily
namespace EMCProof.Weighted
variable {n k t d : ℕ} {G H U V : Family n}

theorem map_free (sub : U ⊆ V) (free : ¬ V.HasHypergraphMatching t) :
    ¬ U.HasHypergraphMatching t := by
  rintro ⟨M,h,w,r⟩
  exact free ⟨M,h.trans sub,w,r⟩

theorem upper_free (h : ∀ A ∈ U, ∃ X ∈ V, X ⊆ A ∧ X.Nonempty)
    (free : ¬ V.HasHypergraphMatching t) : ¬ U.HasHypergraphMatching t := by
  classical
  choose! f m s v using h
  rintro ⟨M,hM,sz,pairs⟩
  have dis (a) (ha : a ∈ M) (b) (hb : b ∈ M) (ne : a ≠ b) :
      Disjoint (f a) (f b) :=
    (pairs ha hb ne).mono (s a (hM ha)) (s b (hM hb))
  apply free
  refine ⟨M.image f,?_,?_,?_⟩
  · intro X hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact m _ (hM ha)
  · rw [card_image_of_injOn,sz]
    intro a ha b hb e
    by_contra ne
    obtain ⟨x,u⟩ := v a (hM ha)
    exact disjoint_left.mp (dis _ ha _ hb ne) u (e ▸ u)
  · intro X hx Y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact dis a ha b hb (fun e => ne (congrArg f e))

theorem monotone_shift (h : U ⊆ V) (i j : Fin n) :
    𝓒 {i} {j} U ⊆ 𝓒 {i} {j} V := by
  intro a m
  rcases UV.mem_compression.mp m with ⟨l,r⟩|⟨_,x,hx,rfl⟩
  · exact UV.mem_compression.mpr (.inl ⟨h l,h r⟩)
  exact UV.compress_mem_compression (h hx)

theorem guard {B : Finset (Fin n)} (b : B ∈ H) (ht : 1 ≤ t)
    (ug : ∀ X ∈ G, X.card = k) (hb : B.card < k)
    (free : ¬ (G ∪ H).HasHypergraphMatching t) :
    ¬ (G.filter (fun A => Disjoint A B)).HasHypergraphMatching (t-1) := by
  rintro ⟨M,h,c,p⟩
  have no : B ∉ M := fun m => hb.ne (ug _ (mem_filter.mp (h m)).1)
  apply free
  refine ⟨insert B M,?_,?_,?_⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl|m
    · exact mem_union_right _ b
    exact mem_union_left _ (mem_filter.mp (h m)).1
  · rw [card_insert_of_notMem no,c,Nat.sub_add_cancel ht]
  · intro a ha e he ne
    rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp he with rfl|v
    · contradiction
    · exact (mem_filter.mp (h v)).2.symm
    · exact (mem_filter.mp (h u)).2
    exact p u v ne

theorem first_level (ht : 2 ≤ t) (hn : n = t*(d+2)-1)
    (ls : LSStatement t (d+2)) (ug : ∀ X ∈ G, X.card = d+2)
    (uh : ∀ X ∈ H, X.card = d+1) (ins : Completes G H)
    (free : ¬ (G ∪ H).HasHypergraphMatching t) :
    ∃ c p : ℕ, 0 < c+p ∧
      (c+p)*G.card ≤ c*n.choose (d+2) + p*star n (t-1) (d+2) ∧
      (c+p)*H.card ≤ p*star n (t-1) (d+1) := by
  let P (A : Family n) := ∃ W : Family n, W.card = H.card ∧
    (∀ X ∈ W, X.card = d+1) ∧ Completes A W ∧ ¬ (A ∪ W).HasHypergraphMatching t
  have stable (A : Family n) (p : P A) (i j : Fin n) (ij : i < j)
      (a : Finset (Fin n)) (_ : a ∈ A) (_ : j ∈ a) (_ : i ∉ a)
      (_ : insert i (a.erase j) ∉ A) : P (𝓒 {i} {j} A) := by
    obtain ⟨W,wc,wu,wi,wf⟩ := p
    have sized : (W : Set (Finset (Fin n))).Sized (d+1) := fun _ h => wu _ h
    exact ⟨𝓒 {i} {j} W,(UV.card_compression _ _ _).trans wc,
      fun _ h => sized.uvCompression (by simp) h,completes_shift ij wi,
      map_free (union_subset (monotone_shift subset_union_left i j)
        (monotone_shift subset_union_right i j)) (compress_free i j wf)⟩
  obtain ⟨A,c,u,_,sh,W,wc,wu,wi,wf⟩ :=
    shift_free_with P stable G ug (map_free subset_union_left free) ⟨H,rfl,uh,ins,free⟩
  have sz : d+2 ≤ n-(t-1) := by
    rw [Nat.mul_succ t (d+1)] at hn
    have := Nat.mul_le_mul_right (d+1) ht
    omega
  rw [← c,← wc]
  apply start sz (by omega) u wu wi
  subst n
  exact (ls_iff_pairs _ _).mp ls A W sh u wu wi (fun B h =>
    guard h (by omega) u (by rw [wu _ h];omega) wf)

theorem interpolation (ht : 2 ≤ t) (hk : 2 ≤ k) (hn : t*k-1 ≤ n)
    (ls : LSStatement t k) (ug : ∀ X ∈ G, X.card = k) (uh : ∀ X ∈ H, X.card = k-1)
    (free : ¬ (G ∪ H).HasHypergraphMatching t) :
    ∃ c p : ℕ, 0 < c+p ∧
      (c+p)*G.card ≤ c*(t*k-1).choose k + p*star n (t-1) k ∧
      (c+p)*H.card ≤ p*star n (t-1) (k-1) := by
  classical
  let A := (layer n k).filter fun X => X ∈ G ∨ ∃ B ∈ H, B ⊆ X
  have sub : G ⊆ A := fun X h => mem_filter.mpr ⟨in_layer.mpr (ug X h),Or.inl h⟩
  have ua : ∀ X ∈ A, X.card = k := fun _ h => in_layer.mp (mem_filter.mp h).1
  have ins : Completes A H := by
    intro B h i hi
    apply mem_filter.mpr
    refine ⟨?_,Or.inr ⟨B,h,subset_insert _ _⟩⟩
    rw [in_layer,card_insert_of_notMem hi,uh _ h];omega
  have f : ¬ (A ∪ H).HasHypergraphMatching t := by
    apply upper_free _ free
    intro X h
    rcases mem_union.mp h with a|v
    · rcases (mem_filter.mp a).2 with g|⟨B,b,s⟩
      · exact ⟨X,mem_union_left _ g,Subset.rfl,card_pos.mp (by rw [ug _ g];omega)⟩
      exact ⟨B,mem_union_right _ b,s,card_pos.mp (by rw [uh _ b];omega)⟩
    exact ⟨X,mem_union_right _ v,Subset.rfl,card_pos.mp (by rw [uh _ v];omega)⟩
  have u : ∃ c p : ℕ, 0 < c+p ∧
      (c+p)*A.card ≤ c*(t*k-1).choose k + p*star n (t-1) k ∧
      (c+p)*H.card ≤ p*star n (t-1) (k-1) := by
    rcases hn.eq_or_lt with e|e
    · subst n
      obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
      exact first_level ht rfl ls ua uh ins f
    exact support ht hk (by omega) ls ua uh ins (map_free subset_union_left f)
  obtain ⟨c,p,o,i,j⟩ := u
  exact ⟨c,p,o,(Nat.mul_le_mul_left _ (card_le_card sub)).trans i,j⟩

end EMCProof.Weighted
