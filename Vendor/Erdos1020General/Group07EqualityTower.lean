module

public import Vendor.Erdos1020General.EqualitySections
public import Vendor.Erdos1020General.Group02SliceStars
public import Vendor.Erdos1020General.Group06ChordExtend

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/EqualityTower.lean -/
section FileEqualityTower
/-! No loss in a two-layer tower implies no loss in any earlier
section, even at a tie. Hence the local classification suffices. -/

namespace Erdos1020.Rigidity
open Finset Twin
variable {n k d q c p : ℕ} {F : Family (n+1)}

private lemma first_exact (pos : 0 < c+p)
    (a : (c+p)*(part F false).card = c*n.choose (d+2) + p*star n (k-1) (d+2))
    (b : (c+p)*(part F true).card = p*star n (k-1) (d+1)) :
    (part F false).card * star n (k-1) (d+1) +
      (part F true).card * (n-(k-1)).choose (d+2) =
      n.choose (d+2) * star n (k-1) (d+1) := by
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc (c+p) (part F true).card,a,b]
  linarith only [congrArg (fun x => p*star n (k-1) (d+1)*x) (star_split n (k-1) (d+2))]

private lemma endpoint {G : Family n}
    (size : d+2 ≤ n-(k-1))
    (a : (c+p)*G.card = c*n.choose (d+2) + p*star n (k-1) (d+2))
    (models : G = layer n (d+2) ∨ IsStar k (d+2) G) :
    (p = 0 ∧ Clique n (d+2) G) ∨ (c = 0 ∧ IsStar k (d+2) G) := by
  have pos := Nat.choose_pos size
  have split := star_split n (k-1) (d+2)
  rcases models with rfl | h
  · rw [layer_size] at a
    have eq : p*(n-(k-1)).choose (d+2) = 0 := by
      linarith only [a,congrArg (fun z => p*z) split]
    refine .inl ⟨(Nat.mul_eq_zero.mp eq).resolve_right pos.ne',univ,by simp,?_⟩
    simp
  rw [h.card,starSize] at a
  have eq : c*(n-(k-1)).choose (d+2) = 0 := by
    linarith only [a,congrArg (fun z => c*z) split]
  exact .inr ⟨(Nat.mul_eq_zero.mp eq).resolve_right pos.ne',h⟩

private lemma extend (size : d+2 ≤ n-(k-1)) (pos : 0 < c+p)
    (sh : IsLeftShifted F) (u : ∀ X ∈ F, X.card = d+2)
    (link : (c+p)*(part F true).card = p*star n (k-1) (d+1))
    (eq : (c+p)*F.card = c*q.choose (d+2) + p*star (n+1) (k-1) (d+2))
    (prev : (p = 0 ∧ Clique q (d+2) (part F false)) ∨
      (c = 0 ∧ IsStar k (d+2) (part F false))) :
    (p = 0 ∧ Clique q (d+2) F) ∨ (c = 0 ∧ IsStar k (d+2) F) := by
  rcases prev with ⟨zero,h⟩ | ⟨zero,h⟩
  · exact .inl (at_clique pos u zero h link)
  exact .inr (at_star size pos sh u zero h eq)

theorem tower_exact (hk : 2 ≤ k) (eq : q = k*(d+2)-1) (size : d+2 ≤ q-(k-1))
    (ls : LSStatement k (d+2)) (tight : TightChord k (d+2) q) (hn : q ≤ n)
    (F : Family (n+1)) (sh : IsLeftShifted F) (u : ∀ X ∈ F, X.card = d+2)
    (free : ¬ F.HasHypergraphMatching k) : Tower n k d q F := by
  induction n, hn using Nat.le_induction with
  | base =>
    have inc := first_link (by omega) sh u free
    have line : (part F false).card * star q (k-1) (d+1) +
        (part F true).card * (q-(k-1)).choose (d+2) ≤
        q.choose (d+2) * star q (k-1) (d+1) := by
      subst q
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card inc)) _)
        (ls _ (part_shifted sh false) (delete_uniform u))
    obtain ⟨c,p,pos,a,b⟩ := start size (by omega) (delete_uniform u) (link_uniform u)
      (completes sh) line
    refine ⟨c,p,pos,a,b,?_⟩
    intro same
    obtain ⟨ta,tb⟩ := equal_layers (by omega) a b same
    have models := tight _ _ (part_shifted sh false) (delete_uniform u) (part_shifted sh true)
      inc (first_exact pos ta tb)
    exact extend size pos sh u tb same (endpoint size ta models)
  | succ n hn ih =>
    obtain ⟨c,p,pos,a,b,prev⟩ := ih _ (part_shifted sh false) (delete_uniform u) (delete_free free)
    have sub := (Nat.mul_le_mul_left (c+p) (card_le_card (next_link sh))).trans b
    have more := link_chord (show d+1 ≤ n-(k-1) by omega) (by omega) pos
      (delete_uniform (link_uniform u)) (link_uniform (link_uniform u))
      (completes (part_shifted sh true)) sub
    have upper := combine (by omega) a b
    have lower : (c+p)*(part F true).card ≤ p*star (n+1) (k-1) (d+1) := by
      rw [split_card (part F true),Nat.mul_add,pascal (by omega),Nat.mul_add p]
      exact Nat.add_le_add sub more
    refine ⟨c,p,pos,upper,lower,?_⟩
    intro same
    obtain ⟨ta,tb⟩ := equal_layers (by omega) upper lower same
    exact extend (by omega) pos sh u tb same (prev ta)

end Erdos1020.Rigidity
end FileEqualityTower

/- Erdos1020General/ChordStep.lean -/
section FileChordStep
/-! A single induction beginning at four rows. The remaining analytic
inputs can be stated just for cuts, without formally assuming LS(4,r). -/

namespace Erdos1020
open Finset Twin

/-- The three-row calculation must exclude just the shifted crossings. -/
def ThreeExclusion : Prop :=
  ∀ r : ℕ, 3 ≤ r → IsEmpty (ChordCut 3 r (3*r-1))

namespace ChordExclusion

theorem inputs (step : ChordExclusion) (base : ThreeExclusion) : ChordInputs := by
  have three (d : ℕ) (hd : 2 ≤ d) : LSStatement 3 d := by
    rcases hd.eq_or_lt with rfl | lt
    · exact ls_graph 3 (by decide)
    exact ChordCut.iff_empty.mpr (base d lt)
  have four (d : ℕ) (hd : 2 ≤ d) : LSStatement 4 d := by
    induction d, hd using Nat.le_induction with
    | base => exact ls_graph 4 (by decide)
    | succ r h ih =>
      apply ChordCut.iff_empty.mpr
      exact step 4 (r+1) le_rfl (by omega) (three _ (by omega)) ih (three _ h)
  refine ⟨fun d h => three d (by omega), fun d h => four d (by omega), ?_⟩
  intro k r hk hr a b c
  exact ChordCut.iff_empty.mpr (step k r (by omega) hr a b c)

theorem chord (step : ChordExclusion) (base : ThreeExclusion) (k r : ℕ)
    (hk : 2 ≤ k) (hr : 2 ≤ r) : LSStatement k r :=
  (step.inputs base).chord k r hk hr

theorem matching (step : ChordExclusion) (base : ThreeExclusion) (r k : ℕ)
    (hr : 1 ≤ r) (hk : 2 ≤ k) : EMCStatement r k :=
  (step.inputs base).matching r k hr hk

theorem sizes (step : ChordExclusion) (base : ThreeExclusion) (n r k : ℕ)
    (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  (step.inputs base).all_sizes n r k hr hk


end ChordExclusion

/-- The fully quantified pair of local exclusions is equivalent to all
two-layer inequalities at positive matching size and rank at least two. -/
theorem chord_equivalence : ThreeExclusion ∧ ChordExclusion ↔
    ∀ k r : ℕ, 2 ≤ k → 2 ≤ r → LSStatement k r := by
  constructor
  · exact fun h => h.2.chord h.1
  intro h
  constructor
  · exact fun r hr => ChordCut.iff_empty.mp (h 3 r (by decide) (by omega))
  intro k r hk hr _ _ _
  exact ChordCut.iff_empty.mp (h k r (by omega) (by omega))

end Erdos1020
end FileChordStep

/- Erdos1020General/EqualityTransfer.lean -/
section FileEqualityTransfer
/-! Equality for arbitrary families follows from the sharp inequality
and the classification of just the first deletion at equality. -/

namespace Erdos1020.Rigidity
open Finset Twin
variable {n k r d : ℕ}

theorem shifted (hk : 2 ≤ k) (hn : k*(d+2) ≤ n+1)
    (ls : LSStatement k (d+2)) (tight : TightChord k (d+2) (k*(d+2)-1))
    (F : Family (n+1)) (sh : IsLeftShifted F) (u : ∀ X ∈ F, X.card = d+2)
    (free : ¬ F.HasHypergraphMatching k) (same : F.card = emcBound (n+1) (d+2) k) :
    Model k (d+2) F := by
  let q := k*(d+2)-1
  have room : d+2 ≤ q-(k-1) := ChordCut.room hk (by omega) rfl
  have hq : q ≤ n := by unfold q; omega
  obtain ⟨c,p,_,a,b,e⟩ := tower_exact hk rfl room ls tight hq F sh u free
  have lo : q.choose (d+2) ≤ F.card ∧ star (n+1) (k-1) (d+2) ≤ F.card := by
    rw [same,emcBound,Nat.mul_comm (d+2) k,show n+1-k+1 = n+1-(k-1) by omega]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  have eq := le_antisymm (combine (by omega) a b)
    (by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left c lo.1) (Nat.mul_le_mul_left p lo.2))
  exact (e eq).imp And.right And.right

theorem transfer (hk : 3 ≤ k) (hr : 2 ≤ r) (pop : k*r ≤ n)
    (ls : LSStatement k r) (tight : TightChord k r (k*r-1)) : Statement n k r := by
  apply from_shifted (reverse hk hr pop)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 2] at *
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n ≠ 0 from (lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) pop).ne')
  exact shifted (by omega) pop ls tight

theorem singletons (F : Family n) (u : ∀ X ∈ F, X.card = 1) (eq : F.card = k-1) :
    Clique (k-1) 1 F := by
  let S := F.biUnion id
  have e (i : Fin n) : i ∈ S ↔ ({i} : Finset (Fin n)) ∈ F := by
    constructor
    · intro h
      obtain ⟨X,hx,xi⟩ := mem_biUnion.mp h
      obtain ⟨j,rfl⟩ := card_eq_one.mp (u X hx)
      have := mem_singleton.mp xi
      exact this.symm ▸ hx
    exact fun h => mem_biUnion.mpr ⟨_,h,mem_singleton_self _⟩
  have name : F = S.powersetCard 1 := by
    ext X
    rw [mem_powersetCard]
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := card_eq_one.mp (u X h)
      exact ⟨singleton_subset_iff.mpr ((e i).mpr h),card_singleton _⟩
    rintro ⟨sub,sz⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp sz
    exact (e i).mp (singleton_subset_iff.mp sub)
  rw [name,card_powersetCard,Nat.choose_one_right] at eq
  exact ⟨S,eq,fun X => by rw [name,mem_powersetCard]⟩

theorem rank_one (hk : 1 ≤ k) (hn : k ≤ n) : Statement n k 1 := by
  intro F u _ eq
  rw [emcBound,Nat.one_mul,Nat.choose_one_right,Nat.choose_one_right,
    Nat.choose_one_right,show n-(n-k+1) = k-1 by omega,max_self] at eq
  exact .inl (by simpa using singletons F u eq)

theorem conditional (step : ChordExclusion) (base : ThreeExclusion)
    (local_eq : ∀ k r : ℕ, 3 ≤ k → 2 ≤ r → TightChord k r (k*r-1))
    (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Model k r F := by
  intro F u free eq
  rw [step.matching base r k hr (by omega) n (by rw [Nat.mul_comm]; omega)] at eq
  rcases hr.eq_or_lt with rfl | lt
  · exact rank_one (by omega) (by omega) _ u free eq
  exact transfer hk lt pop (step.chord base k r (by omega) lt) (local_eq k r hk lt) _ u free eq

end Erdos1020.Rigidity
end FileEqualityTransfer

/- Erdos1020General/GraphRigidity.lean -/
section FileGraphRigidity
/-! No equality assumption is needed at rank two. The anti-diagonal
pivot of the graph proof is forced to be its last possible value. -/

namespace Erdos1020.Rigidity
open Finset Twin GraphChord
variable {k n : ℕ}

private lemma force_last {i j : ℕ} (nk : n = 2*k-1)
    (hi : 1 ≤ i) (ik : i < k) (hj : j = n-i)
    (eq : ((n-i).choose 2 - (j-i).choose 2)*2 ≤ k*i) : i = k-1 := by
  let z := j-i-1
  have p : n-i = z+1+i := by unfold z; omega
  have q : j-i = z+1 := by unfold z; omega
  rw [Nat.sub_mul,twice,twice,p,q,show z+1+i-1 = z+i by omega,Nat.add_sub_cancel] at eq
  have le : (z+1+i)*(z+i) ≤ k*i+(z+1)*z := Nat.sub_le_iff_le_add.mp eq
  apply le_antisymm (by omega)
  by_contra! h
  have gt := Nat.mul_lt_mul_of_pos_right (show k < 2*(z+1)+i-1 by omega) hi
  have e : 2*(z+1)+i-1 = 2*z+1+i := by omega
  rw [e] at gt
  nlinarith only [le,gt]

theorem graph_tight (hk : 2 ≤ k) (pop : n = k*2-1) : TightChord k 2 n := by
  classical
  intro G H sh ug _ sub line
  have nk : n = 2*k-1 := by omega
  have cap : n-(k-1) = k := by omega
  have star_eq : star n (k-1) (2-1) = k-1 := by
    change n.choose 1 - (n-(k-1)).choose 1 = k-1
    rw [cap,Nat.choose_one_right,Nat.choose_one_right]
    omega
  rw [cap,star_eq] at line
  by_cases emp : H = ∅
  · rw [emp,card_empty,zero_mul,add_zero] at line
    apply Or.inl
    apply eq_of_subset_of_card_le (fun _ m => in_layer.mpr (ug _ m))
    rw [layer_size]
    exact Nat.le_of_mul_le_mul_right line.ge (by omega)
  have uh : ∀ X ∈ H, X.card = 1 := fun _ h => in_layer.mp (mem_filter.mp (sub h)).1
  have ins : Completes G H := fun _ h => (mem_filter.mp (sub h)).2.1
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨w,rfl⟩ := card_eq_one.mp (uh _ ha)
  obtain ⟨i,j,hi,ik,hj,miss⟩ := pivot nk sh w (mem_filter.mp (sub ha)).2.2
  have ij : i < j := by omega
  have limit := first sh ins uh ij miss
  have rect := rectangle sh ug ij miss
  have exact_two : G.card*2+k*H.card = n.choose 2*2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k-1 by omega)
    linarith only [congrArg (· * 2) line,congrArg (H.card * ·) (twice k)]
  have fit : ((n-i.val).choose 2-(j.val-i.val).choose 2)*2 ≤ k*i.val := by
    have := Nat.mul_le_mul_left k limit
    omega
  have edge := force_last nk hi ik hj fit
  apply Or.inr
  apply Covered.full _ ug
  · change star n (k-1) 2 ≤ G.card
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k-1 by omega)
    have split := star_split n (k-1) 2
    rw [cap] at split
    rw [edge] at limit
    linarith only [line,Nat.mul_le_mul_right (k.choose 2) limit,
      congrArg (· * (k-1)) split]
  refine ⟨Iio i,by rw [Fin.card_Iio,edge],?_⟩
  intro X hx dis
  obtain ⟨a,b,ab,rfl⟩ := sorted (ug _ hx)
  have ia : i ≤ a := le_of_not_gt (fun e => disjoint_left.mp dis (by simp) (mem_Iio.mpr e))
  exact miss (lower sh ij ab ia (by omega) hx)

theorem graph (hk : 3 ≤ k) (pop : k*2 ≤ n) : Statement n k 2 :=
  transfer hk le_rfl pop (ls_graph k (by omega)) (graph_tight (by omega) rfl)

/-- The outstanding sharpness hypothesis concerns only higher ranks.
It is enough to classify the initial upper layer on the equality line. -/
theorem all_ranks (step : ChordExclusion) (base : ThreeExclusion)
    (sharp : ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → TightChord k r (k*r-1))
    {r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Model k r F := by
  refine conditional step base ?_ hk hr pop
  intro s j hs hj
  rcases hj.eq_or_lt with rfl | lt
  · exact graph_tight (by omega) rfl
  exact sharp s j hs lt

end Erdos1020.Rigidity
end FileGraphRigidity
