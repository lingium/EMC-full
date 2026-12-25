module

public import Vendor.Erdos1020General.Group02SliceStars
public import Vendor.Erdos1020General.Group01TwinShift

@[expose] public section

/-!
A direct two-layer argument at three rows of rank three.
Two disjoint short edges force sixteen distinct missing triples.
With at least eleven short edges the shifts force a cover on the first two labels.
-/
open Finset Erdos1020 Erdos1020.Twin
namespace EMCProof.Eight
abbrev Set8 := Finset (Fin 8)
abbrev Fam8 := Family 8
variable {G H : Fam8} {X Y Z : Set8}

theorem avoid_ten (sz : Y.card = 2)
    (guard : ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2) :
    10 ≤ (Yᶜ.powersetCard 3 \ G).card := by
  have h : Yᶜ.card = 2*3 := by rw [card_compl,Fintype.card_fin,sz]
  have a := guard_half (by decide : 1 ≤ 3) h guard
  have b := card_sdiff_add_card_inter (Yᶜ.powersetCard 3) G
  rw [card_powersetCard,h,show (2*3:ℕ).choose 3 = 20 by decide] at b
  rw [show (2*3:ℕ).choose 3 = 20 by decide] at a
  omega

theorem disjoint_bound (ug : ∀ X ∈ G, X.card = 3)
    (sy : Y.card = 2) (sz : Z.card = 2) (dyz : Disjoint Y Z)
    (gy : ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (gz : ¬ (G.filter fun X => Disjoint X Z).HasHypergraphMatching 2) :
    G.card ≤ 40 := by
  let A := Yᶜ.powersetCard 3 \ G
  let B := Zᶜ.powersetCard 3 \ G
  have ha : 10 ≤ A.card := avoid_ten sy gy
  have hb : 10 ≤ B.card := avoid_ten sz gz
  have sub : A ∩ B ⊆ (Y ∪ Z)ᶜ.powersetCard 3 := by
    intro U hu
    obtain ⟨a,b⟩ := mem_inter.mp hu
    obtain ⟨ay,s⟩ := mem_powersetCard.mp (mem_sdiff.mp a).1
    have az := (mem_powersetCard.mp (mem_sdiff.mp b).1).1
    exact mem_powersetCard.mpr ⟨fun j hj => mem_compl.mpr
      (fun h => (mem_union.mp h).elim (mem_compl.mp (ay hj)) (mem_compl.mp (az hj))),s⟩
  have small := card_le_card sub
  rw [card_powersetCard,card_compl,Fintype.card_fin,card_union_of_disjoint dyz,sy,sz,
    show (8-(2+2):ℕ).choose 3 = 4 by decide] at small
  have union := card_union_add_card_inter A B
  have missing : A ∪ B ⊆ layer 8 3 \ G := by
    intro U hu
    rcases mem_union.mp hu with h | h
    all_goals exact mem_sdiff.mpr ⟨in_layer.mpr (mem_powersetCard.mp (mem_sdiff.mp h).1).2,
      (mem_sdiff.mp h).2⟩
  have cap := card_le_card missing
  have all := card_sdiff_add_card_eq_card (show G ⊆ layer 8 3 from fun U hu => in_layer.mpr (ug U hu))
  rw [layer_size,show (8:ℕ).choose 3 = 56 by decide] at all
  omega

theorem shift_pair (sh : IsLeftShifted H) {a b i j : Fin 8} (h : ({a,b} : Set8) ∈ H)
    (ab : a < b) (ij : i < j) (ia : i ≤ a) (jb : j ≤ b) :
    ({i,j} : Set8) ∈ H := by
  have ib := ia.trans_lt ab
  have first : ({i,b} : Set8) ∈ H := by
    rcases ia.eq_or_lt with rfl | lt
    · exact h
    have t := sh i a lt _ h (by simp) (by simp [lt.ne,ib.ne])
    simpa [ab.ne,ab.ne'] using t
  rcases jb.eq_or_lt with rfl | lt
  · exact first
  have t := sh j b lt _ first (by simp) (by simp [ij.ne',lt.ne])
  rw [pair_comm i b,erase_insert (by simp [ib.ne']),pair_comm j i] at t
  exact t

def allowed (d : ℕ) (i j : Fin 8) : Finset (Fin 8 × Fin 8) :=
  univ.filter fun t => t.1 < t.2 ∧ t.1.val < d ∧ ¬ (i ≤ t.1 ∧ j ≤ t.2)

theorem count_pair (sh : IsLeftShifted H) (uh : ∀ Y ∈ H, Y.card = 2)
    (d : ℕ) (restriction : ∀ a b : Fin 8, a < b → ({a,b} : Set8) ∈ H → a.val < d)
    {i j : Fin 8} (ij : i < j) (miss : ({i,j} : Set8) ∉ H) :
    H.card ≤ (allowed d i j).card := by
  let pair := fun t : Fin 8 × Fin 8 => ({t.1,t.2} : Set8)
  have take (a b : Fin 8) (lt : a < b) (h : ({a,b} : Set8) ∈ H) :
      ({a,b} : Set8) ∈ (allowed d i j).image pair := by
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,lt,restriction a b lt h,
      fun p => miss (shift_pair sh h lt ij p.1 p.2)⟩,rfl⟩
  apply le_trans _ (card_image_le (s := allowed d i j) (f := pair))
  apply card_le_card
  intro Y hy
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (uh Y hy)
  rcases lt_or_gt_of_ne ne with ab|ba
  · exact take a b ab hy
  rw [pair_comm] at hy ⊢
  exact take b a ba hy

theorem first_of_disjoint (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = 3)
    (outside : ∃ X ∈ G, Disjoint X ({0,1} : Set8)) : ({2,3,4} : Set8) ∈ G := by
  let C : Set8 := {0,1}
  let T : Set8 := {2,3,4}
  let A := G.filter fun X => Disjoint X C
  obtain ⟨B,mem,disjoint⟩ := outside
  have ne : A.Nonempty := ⟨B,mem_filter.mpr ⟨mem,disjoint⟩⟩
  obtain ⟨X,hx,minimal⟩ := A.exists_min_image (fun Y => (Y \ T).card) ne
  obtain ⟨m,dis⟩ := mem_filter.mp hx
  have eq : X.card = T.card := (ug _ m).trans (by decide)
  by_cases sub : X ⊆ T
  · change T ∈ G
    rwa [← eq_of_subset_of_card_le sub eq.ge]
  obtain ⟨j,hj,out⟩ := not_subset.mp sub
  obtain ⟨i,hi,off⟩ := not_subset.mp (show ¬ T ⊆ X from
    fun t => sub (eq_of_subset_of_card_le t eq.le).symm.subset)
  have lower : ∀ i ∈ T, ∀ j : Fin 8, j ∉ C → j ∉ T → i < j := by decide +kernel
  have lt := lower i hi j (disjoint_left.mp dis hj) out
  have h' : insert i (X.erase j) ∈ A := by
    refine mem_filter.mpr ⟨sh _ _ lt _ m hj off,disjoint_left.mpr ?_⟩
    intro t ht hc
    rcases mem_insert.mp ht with rfl|h
    · exact (disjoint_left.mp (show Disjoint T C by decide) hi hc)
    exact disjoint_left.mp dis (mem_erase.mp h).2 hc
  have strict : insert i (X.erase j) \ T ⊂ X \ T := by
    constructor
    · intro t ht
      obtain ⟨a,b⟩ := mem_sdiff.mp ht
      rcases mem_insert.mp a with rfl | a
      · exact (b hi).elim
      exact mem_sdiff.mpr ⟨(mem_erase.mp a).2,b⟩
    · intro h
      have c := (mem_sdiff.mp (h (show j ∈ X \ T from mem_sdiff.mpr ⟨hj,out⟩))).1
      exact (mem_insert.mp c).elim (fun e => lt.ne' e) (notMem_erase _ _)
  exact ((minimal _ h').not_gt (card_lt_card strict)).elim

theorem first_triple (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = 3)
    (large : 36 < G.card) : ({2,3,4} : Set8) ∈ G := by
  let C : Set8 := {0,1}
  let A := G.filter fun X => Disjoint X C
  have ne : A.Nonempty := by
    by_contra none
    have sub : G ⊆ layer 8 3 \ Cᶜ.powersetCard 3 := by
      intro X hx
      refine mem_sdiff.mpr ⟨in_layer.mpr (ug _ hx),fun h => none ⟨X,mem_filter.mpr ⟨hx,?_⟩⟩⟩
      exact subset_compl_iff_disjoint_right.mp (mem_powersetCard.mp h).1
    have lt := card_le_card sub
    have le : Cᶜ.powersetCard 3 ⊆ layer 8 3 :=
      fun X h => in_layer.mpr (mem_powersetCard.mp h).2
    rw [card_sdiff_of_subset le,layer_size,card_powersetCard,card_compl,Fintype.card_fin,
        show C.card = 2 by decide] at lt
    exact large.not_ge lt
  obtain ⟨X,hX⟩ := ne
  exact first_of_disjoint sh ug ⟨X,mem_filter.mp hX⟩

theorem forced (sh : IsLeftShifted G) (_ug : ∀ X ∈ G, X.card = 3)
    (out : ({2,3,4} : Set8) ∈ G) (many : 10 < (eligible 3 3 G).card) : False := by
  classical
  let H := eligible 3 3 G
  have hl : IsLeftShifted H := eligible_shifted sh
  have uh : ∀ Y ∈ H, Y.card = 2 := fun _ h => in_layer.mp (mem_filter.mp h).1
  have add (Y : Set8) (y : Y ∈ H) (a : Fin 8) (no : a ∉ Y) : insert a Y ∈ G :=
    (mem_filter.mp y).2.1 _ no
  have guard (Y : Set8) (y : Y ∈ H) : ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2 :=
    (mem_filter.mp y).2.2
  have all : ∀ a b : Fin 8, a < b → ({a,b} : Set8) ∈ H → a.val < 8 := fun a _ _ _ => a.isLt
  have p05 : ({0,5} : Set8) ∈ H := by
    by_contra miss
    exact many.not_ge ((count_pair hl uh 8 all (by decide : (0:Fin 8) < 5) miss).trans
      (by decide +kernel))
  have p14 : ({1,4} : Set8) ∈ H := by
    by_contra miss
    exact many.not_ge ((count_pair hl uh 8 all (by decide : (1:Fin 8) < 4) miss).trans
      (by decide +kernel))
  have p23 : ({2,3} : Set8) ∉ H := by
    intro pair
    exact guard _ pair (outside_pair (add _ p05 6 (by decide)) (add _ p14 7 (by decide))
      (by decide) (by decide) (by decide) (by decide))
  have two : ∀ a b : Fin 8, a < b → ({a,b} : Set8) ∈ H → a.val < 2 := by
    intro a b ab h
    by_contra neg
    exact p23 (shift_pair hl h ab (by decide) (by omega) (by omega))
  have p15 : ({1,5} : Set8) ∈ H := by
    by_contra miss
    exact many.not_ge ((count_pair hl uh 2 two (by decide : (1:Fin 8) < 5) miss).trans
      (by decide +kernel))
  have p06 : ({0,6} : Set8) ∈ H := by
    by_contra miss
    exact many.not_ge ((count_pair hl uh 2 two (by decide : (0:Fin 8) < 6) miss).trans
      (by decide +kernel))
  exact guard _ p15 (outside_pair out (add _ p06 7 (by decide))
    (by decide) (by decide) (by decide) (by decide))

theorem big (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = 3)
    (large : 36 < G.card) (many : 10 < (eligible 3 3 G).card) : False := by
  exact forced sh ug (first_triple sh ug large) many

theorem ls33 : LSStatement 3 3 := by
  classical
  intro G sh ug
  change Fam8 at G
  let H := eligible 3 3 G
  have unif : ∀ X ∈ G, X.card = 3 := ug
  have uh : ∀ Y ∈ H, Y.card = 2 := fun _ h => in_layer.mp (mem_filter.mp h).1
  have ins : Completes G H := fun _ h => (mem_filter.mp h).2.1
  have guard (Y : Set8) (y : Y ∈ H) : ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2 :=
    (mem_filter.mp y).2.2
  by_cases low : G.card ≤ 36
  · have hh := link_chord (c := 0) (p := 1) (show 2+1 ≤ 8-2 by decide)
      (by decide) (by decide) unif uh ins
      (show (0+1)*G.card ≤ 0*(8:ℕ).choose 3 + 1*Twin.star 8 2 3 by simpa [show Twin.star 8 2 3 = 36 by decide] using low)
    change G.card * 13 + H.card * 20 ≤ 56 * 13
    have h : H.card ≤ 13 := by simpa [show Twin.star 8 2 2 = 13 by decide] using hh
    omega
  have small : H.card ≤ 10 := not_lt.mp (big sh unif (by omega))
  by_cases inter : ∀ Y ∈ H, ∀ Z ∈ H, ¬Disjoint Y Z
  · exact chord_intersecting (by decide) rfl unif uh guard inter
  push Not at inter
  obtain ⟨Y,hy,Z,hz,dis⟩ := inter
  have b := disjoint_bound unif (uh _ hy) (uh _ hz) dis (guard _ hy) (guard _ hz)
  change G.card * 13 + H.card * 20 ≤ 56 * 13
  omega

theorem allGroundSets : EMCStatement 3 3 := twinEndBridge (by decide) (by decide) ls33

end EMCProof.Eight
