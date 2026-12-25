module

public import Vendor.Erdos1020General.Group01TwinShift

@[expose] public section

/-!
The two-layer interpolation, proved with a single last-label step.
On n ≥ tk only the long family needs to be matching-free, provided every
extension of every short member belongs to it. The same two weights bound
both layers. No assumption is made on the ordering of the initial families.
-/
open Finset Erdos1020 Erdos1020.Twin
open scoped FinsetFamily
namespace EMCProof.Weighted
variable {n t d : ℕ} {i j x : Fin n} {a : Finset (Fin n)} {G H : Family n}

theorem through_insert (xj : x ≠ j) (xi : x ≠ i) (ja : j ∈ a) (ia : i ∉ a) :
    UV.compress {i} {j} (insert x a) = insert x (UV.compress {i} {j} a) := by
  rw [slide (mem_insert_of_mem ja) (show i ∉ insert x a by simp [Ne.symm xi,ia]),
    slide ja ia,erase_insert_of_ne xj,insert_comm]

theorem stays (cond : ¬ (j ∈ a ∧ i ∉ a)) :
    UV.compress {i} {j} a = a := by
  rw [UV.compress,ite_eq_right]
  exact fun p => cond ⟨singleton_subset_iff.mp p.2,disjoint_singleton_left.mp p.1⟩

theorem completes_shift (_ij : i < j) (ins : Completes G H) :
    Completes (𝓒 {i} {j} G) (𝓒 {i} {j} H) := by
  intro a ha x hx
  rcases UV.mem_compression.mp ha with ⟨aH,cH⟩ | ⟨aH,b,bH,rfl⟩
  · have base := ins _ aH x hx
    refine UV.mem_compression.mpr (.inl ⟨base,?_⟩)
    by_cases q : j ∈ insert x a ∧ i ∉ insert x a
    · have ia : i ∉ a := fun h => q.2 (mem_insert_of_mem h)
      have xi : x ≠ i := fun e => q.2 (e ▸ mem_insert_self _ _)
      by_cases xj : x = j
      · subst x
        rw [slide q.1 q.2,erase_insert hx]
        exact ins _ aH _ ia
      have ja := (mem_insert.mp q.1).resolve_left (Ne.symm xj)
      rw [through_insert xj xi ja ia]
      apply ins _ cH
      rw [slide ja ia]
      simp [xi,hx]
    rw [stays q]
    exact base
  have m : j ∈ b ∧ i ∉ b := by
    by_contra u
    exact aH (by rwa [stays u])
  have xi : x ≠ i := by
    rw [slide m.1 m.2] at hx
    exact fun e => hx (e.symm ▸ mem_insert_self _ _)
  by_cases xj : x = j
  · subst x
    rw [slide m.1 m.2,insert_comm,insert_erase m.1]
    have e := ins _ bH i m.2
    exact UV.mem_compression.mpr (.inl ⟨e,by rw [stays (by simp)];exact e⟩)
  have xb : x ∉ b := by
    rw [slide m.1 m.2] at hx
    exact fun u => hx (mem_insert_of_mem (mem_erase.mpr ⟨xj,u⟩))
  rw [← through_insert xj xi m.1 m.2]
  exact UV.compress_mem_compression (ins _ bH _ xb)

theorem shift_both (ug : ∀ X ∈ G, X.card = d+2) (uh : ∀ X ∈ H, X.card = d+1)
    (ins : Completes G H) (free : ¬ G.HasHypergraphMatching t) :
    ∃ G' H' : Family n, G'.card = G.card ∧ H'.card = H.card ∧ IsLeftShifted G' ∧
      (∀ X ∈ G', X.card = d+2) ∧ (∀ X ∈ H', X.card = d+1) ∧
      Completes G' H' ∧ ¬ G'.HasHypergraphMatching t := by
  let P (U : Family n) := ∃ W : Family n, W.card = H.card ∧
    (∀ X ∈ W, X.card = d+1) ∧ Completes U W
  have stable (U : Family n) (w : P U) (i j : Fin n) (ij : i < j)
      (a : Finset (Fin n)) (_ : a ∈ U) (_ : j ∈ a) (_ : i ∉ a)
      (_ : insert i (a.erase j) ∉ U) : P (𝓒 {i} {j} U) := by
    obtain ⟨W,wc,wu,wi⟩ := w
    have sized : (W : Set (Finset (Fin n))).Sized (d+1) := fun _ h => wu _ h
    exact ⟨𝓒 {i} {j} W,(UV.card_compression _ _ _).trans wc,
      fun _ h => sized.uvCompression (by simp) h, completes_shift ij wi⟩
  obtain ⟨U,c,u,f,q,W,wc,wu,wi⟩ := shift_free_with P stable G ug free ⟨H,rfl,uh,ins⟩
  exact ⟨U,W,c,wc,q,u,wu,wi,f⟩

theorem split_short {G H : Family (n+1)} (h : Completes G H) :
    part H false ⊆ part G true ∧ Completes (part G true) (part H true) := by
  constructor
  · intro a ha
    have q := h _ (mem_part.mp ha) (Fin.last n) (by simp [liftEdge])
    exact mem_part.mpr q
  intro a ha i hi
  have q := h _ (mem_part.mp ha) i.castSucc (by simpa using hi)
  rw [mem_part]
  simpa [liftEdge,insert_comm] using q

theorem tower_two {G H : Family (n+1)}
    (ht : 2 ≤ t) (hn : t*(d+2)-1 ≤ n) (ls : LSStatement t (d+2))
    (ug : ∀ X ∈ G, X.card = d+2) (uh : ∀ X ∈ H, X.card = d+1)
    (ins : Completes G H) (free : ¬ G.HasHypergraphMatching t) :
    ∃ c p : ℕ, 0 < c+p ∧
      (c+p)*G.card ≤ c*(t*(d+2)-1).choose (d+2) + p*star (n+1) (t-1) (d+2) ∧
      (c+p)*H.card ≤ p*star (n+1) (t-1) (d+1) := by
  obtain ⟨U,W,eq,eq',sh,u,w,q,f⟩ := shift_both ug uh ins free
  have size : d+2 ≤ t*(d+2)-1-(t-1) := by
    rw [Nat.mul_succ t (d+1)]
    have := Nat.mul_le_mul_right (d+1) ht
    omega
  have pn : t-1 ≤ n := by omega
  obtain ⟨c,p,pos,a,b⟩ := tower ht rfl size ls hn U sh u f
  obtain ⟨left,right⟩ := split_short q
  have h := (Nat.mul_le_mul_left (c+p) (card_le_card left)).trans b
  have g := link_chord (show d+1 ≤ n-(t-1) by omega) (by omega) pos
    (link_uniform u) (link_uniform w) right b
  refine ⟨c,p,pos,?_,?_⟩
  · rw [← eq]
    exact combine pn a b
  rw [← eq',split_card W,Nat.mul_add,pascal pn,Nat.mul_add p]
  exact Nat.add_le_add h g

theorem support {k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k) (hn : t*k ≤ n)
    (ls : LSStatement t k) (ug : ∀ X ∈ G, X.card = k) (uh : ∀ X ∈ H, X.card = k-1)
    (ins : Completes G H) (free : ¬ G.HasHypergraphMatching t) :
    ∃ c p : ℕ, 0 < c+p ∧
      (c+p)*G.card ≤ c*(t*k-1).choose k + p*star n (t-1) k ∧
      (c+p)*H.card ≤ p*star n (t-1) (k-1) := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+2 := ⟨k-2,by omega⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n ≠ 0 from (lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hn).ne')
  exact tower_two ht (by omega) ls ug uh ins free

end EMCProof.Weighted
