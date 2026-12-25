module

/- Adapted from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md. -/
public import Vendor.Erdos1020General.ChordLine
public import Vendor.Erdos1020General.ChordInterior

@[expose] public section

/-!
The full-support reduction. Starting with a violation of the two-layer
inequality, multiply every eligible short row by one and the same constant.
No member is removed. The proof of nonfull adapts the complement argument
of Hjulskov's ChordInterior.lean (MIT, see Vendor/README.md).
-/
open Finset EMC Erdos1020 Erdos1020.Twin Erdos1020.Slice
namespace EMCProof.Rescale
noncomputable section
variable {n t k : ℕ} {G H : Family n}

def scaled (q : ℝ) (H : Family n) : Row n → ℝ := fun Y => q*ind H Y

theorem support {q : ℝ} (a : 0 < q) (H : Family n) (Y : Row n) :
    0 < scaled q H Y ↔ Y ∈ H := by
  by_cases m : Y ∈ H <;> simp [scaled,ind,m,a]

theorem pair {q : ℝ} (a : 0 < q) (b : q ≤ 1) (p : Pair t k G (ind H)) :
    Pair t k G (scaled q H) := by
  refine ⟨p.shifted,p.uniform,?_,?_,?_⟩
  · intro Y i j u v w
    exact mul_le_mul_of_nonneg_left (p.dec Y i j u v w) a.le
  · intro Y
    obtain ⟨l,r⟩ := p.range Y
    exact ⟨mul_nonneg a.le l,(mul_le_of_le_one_left l b).trans r⟩
  · intro Y h
    exact p.support Y (by simp [ind,(support a H Y).mp h])

theorem weight {g u m c : ℕ} (a : g < c) (b : 0 < u)
    (bad : c*u < g*u+m) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ (g:ℝ)*u+q*m = c*u := by
  have positive : (0:ℝ) < (c:ℝ)*u-(g:ℝ)*u := sub_pos.mpr
    (by exact_mod_cast Nat.mul_lt_mul_of_pos_right a b)
  have e : (c:ℝ)*u-(g:ℝ)*u < m := by
    have e : (c:ℝ)*u < (g:ℝ)*u+m := by exact_mod_cast bad
    linarith only [e]
  have p := positive.trans e
  refine ⟨((c:ℝ)*u-(g:ℝ)*u)/m,div_pos positive p,(div_lt_one p).mpr e,?_⟩
  rw [div_mul_cancel₀ _ p.ne']
  ring

theorem nonfull (hk : 2 ≤ k) (pop : n = t*k-1)
    (u : ∀ X ∈ G, X.card = k) (m : (eligible t k G).Nonempty) :
    G.card < n.choose k := by
  classical
  have sub : G ⊆ Twin.layer n k := fun _ h => in_layer.mpr (u _ h)
  by_contra! h
  have full := eq_of_subset_of_card_le sub (by rwa [layer_size])
  obtain ⟨Y,hy⟩ := m
  obtain ⟨w,_,free⟩ := mem_filter.mp hy
  have sz := in_layer.mp w
  have room : (t-1)*k ≤ Yᶜ.card := by
    rw [card_compl,Fintype.card_fin,Nat.sub_mul,one_mul]
    omega
  obtain ⟨M,small,num,dis⟩ := matching_on Yᶜ (by omega : 1 ≤ k) room
  apply free
  refine ⟨M,?_,num,dis⟩
  intro X hx
  obtain ⟨inc,card⟩ := mem_powersetCard.mp (small hx)
  exact mem_filter.mpr ⟨by rw [full]; exact in_layer.mpr card,
    (subset_compl_iff_disjoint_left.mp inc).symm⟩

theorem reduce (ht : 2 ≤ t) (hk : 2 ≤ k) (pop : n = t*k-1)
    (sh : IsLeftShifted G) (u : ∀ X ∈ G, X.card = k)
    (bad : n.choose k * star n (t-1) (k-1) <
      G.card * star n (t-1) (k-1)+(eligible t k G).card*(n-(t-1)).choose k) :
    star n (t-1) k < G.card ∧ G.card < n.choose k ∧
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ OnLine t k G (scaled q (eligible t k G)) := by
  classical
  have high : star n (t-1) k < G.card := by
    by_contra! small
    have h := ChordCut.to_star ht hk pop u (Subset.refl (eligible t k G)) small
    apply bad.not_ge
    refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_right _ h)) ?_
    rw [Nat.mul_comm (star n (t-1) (k-1)),← Nat.add_mul,star_split]
  have mem : (eligible t k G).Nonempty := by
    by_contra none
    have empty := Finset.not_nonempty_iff_eq_empty.mp none
    have a : G ⊆ Twin.layer n k := fun _ h => in_layer.mpr (u _ h)
    have b := card_le_card a
    rw [layer_size] at b
    rw [empty,card_empty,zero_mul,add_zero] at bad
    exact bad.not_ge (Nat.mul_le_mul_right _ b)
  have g := nonfull hk pop u mem
  have room := ChordCut.room ht hk pop
  have pos : 0 < star n (t-1) (k-1) := by
    have e := ChordCut.strict_lower ht hk pop
    unfold ChordCut.avoidance at e
    have h : (0:ℚ) < n.choose (k-1) := by
      exact_mod_cast Nat.choose_pos (show k-1 ≤ n by omega)
    exact Nat.sub_pos_of_lt (by exact_mod_cast (div_lt_one h).mp e)
  obtain ⟨q,a,b,m⟩ := weight g pos bad
  have p : Pair t k G (ind (eligible t k G)) :=
    Pair.actual sh u (eligible_shifted sh) (Subset.refl _)
  refine ⟨high,g,q,a,b,pair a b.le p,?_⟩
  rw [balance_iff ht hk pop u]
  have v : ∀ Y ∈ eligible t k G, Y.card = k-1 :=
    fun _ h => in_layer.mp (mem_filter.mp h).1
  simp only [scaled,← mul_sum,count_sum v]
  rw [Nat.cast_mul,← mul_assoc] at m
  exact m

theorem chord (ht : 2 ≤ t) (hk : 2 ≤ k) (classify : Classifies t k) : LSStatement t k := by
  intro G sh u
  by_contra! bad
  obtain ⟨high,g,q,_,_,line⟩ := reduce ht hk rfl sh u bad
  rcases classify _ _ line with full|st
  · rw [full,layer_size] at g
    exact g.false
  exact high.ne' st.card

end
end EMCProof.Rescale
