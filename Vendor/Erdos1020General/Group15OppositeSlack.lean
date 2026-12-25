module

public import Vendor.Erdos1020General.Group14LayerTest
public import Vendor.Erdos1020General.Group11LabelFourth

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/OppositeSlack.lean -/
section FileOppositeSlack
/-! The two-element coefficient for the off-row slack. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r : ℕ} {G : Family n} {H f : Row n → ℝ}

theorem away (p : Probability r f) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    (1-rate n r/2)*mean r f*(1-mean r f) ≤ mean r f - ip r (K r univ f) f := by
  obtain ⟨pn,le⟩ := linear_size (by omega : 1 ≤ r) (by omega : r < n) f
  have b := projected_fin hr (by omega : 2*r ≤ n) f
  have l := mul_le_mul_of_nonneg_right (three_rates hr pop).1 (sub_nonneg.mpr le)
  have w : -(mean r f*(1-mean r f))/2 ≤ ip r (D r f) f := by
    linarith only [b.1,l,pn,p.variance_bound]
  have z := mul_le_mul_of_nonneg_left w (rate_pos (by omega) (by omega : r < n)).le
  rw [D_pair (by omega) (by omega)] at z
  linarith only [z]

theorem smaller_coeff (hr : 2 ≤ r) (pop : n = 3*r-1) :
    alpha n 2 r * upWeight 2 r * (1-rate n r/2) = (3-2*(1/(r:ℝ)))/8 := by
  have e := div_rate (k := 2) le_rfl hr pop 1
  have u := rate_pos hr (by omega : r < n)
  have a : alpha n 2 r * upWeight 2 r * (1-rate n r/2) = (1/rate n r)/4-1/8 := by
    rw [alpha,upWeight,Weights.two_eq hr]
    norm_num [xParam]
    field_simp
    ring
  rw [a,e]
  norm_num
  ring

theorem lower_total (p : Pair 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    (3-2*(1/(r:ℝ)))/8 * excess r G H * (1-excess r G H) ≤ totalSlack 2 r G H := by
  have h : 2 ≤ r := by omega
  have ls := LS3Hall.ls_two r (by omega)
  have hn : r < n := by omega
  rw [← smaller_coeff h pop,← gap_mean hn.le,mul_assoc,mul_assoc]
  have w := mul_le_mul_of_nonneg_left (away (p.gap_prob (by omega)) hr pop)
    (mul_pos (alpha_range (k := 2) le_rfl h hn).1 (up_pos le_rfl h)).le
  exact le_trans (by linarith only [w]) (p.mixed_alpha (k := 2) le_rfl h pop ls)

def Pay (b y e : ℝ) :=
  let d := 1/2-b
  let mu := 1/2+d*(1-e)
  (1-e)*((3-2*y)/8*e+(2-y)*mu*d)

theorem lower_pair (p : OnLine 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    let T := upperTest 2 r G H
    Pay (lowWeight 3 r) (1/(r:ℝ)) (excess r G H) ≤ ip r (D r T) T := by
  have h : 2 ≤ r := by omega
  have hn : r < n := by omega
  have pb := low_pos (k := 3) (by decide) h
  have pr := rate_pos h hn
  have a := lower_total p.toPair hr pop
  have eq : lowWeight 3 r * mean r (upperTest 2 r G H) * avgSlack 2 r G H =
      -(mean r (upperTest 2 r G H) / rate n r) *
        (lowWeight 2 r - lowWeight 3 r) * (1-excess r G H) := by
    rw [p.slack_mean hn.le]
    field_simp
  rw [total_decomposition (k := 2) le_rfl h hn,eq,div_rate (k := 2) le_rfl h pop,
    p.test_average hn.le,upWeight,Weights.two_eq h] at a
  norm_num only [Nat.cast_ofNat] at a
  dsimp only [Pay]
  linarith only [a]

theorem pay_tests (p : OnLine 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    let e := excess r G H
    let V := varLimit n 2 r e (mean (r-1) H)
    let w := Pay (lowWeight 3 r) (1/(r:ℝ)) e
    w ≤ V ∧ w ≤ lowWeight 3 r ^ 2 * energy 2 r G H + V/4 := by
  have h : 2 ≤ r := by omega
  have hn : r < n := by omega
  have b := p.test_variance (by omega) hn.le
  obtain ⟨l,u,_⟩ := higher (p.blend_prob h 2 le_rfl) hr pop
  rw [scaled_energy (k := 2) le_rfl h hn] at u
  have a := lower_pair p hr pop
  exact ⟨a.trans (l.trans b),a.trans (u.trans (add_le_add_right
    (div_le_div_of_nonneg_right b (show (0:ℝ) ≤ 4 by norm_num)) _))⟩

end Erdos1020.Slice.Ordered
end
end FileOppositeSlack

/- Erdos1020General/OppositeClique.lean -/
section FileOppositeClique
/-! Numerical restriction on the excess at three rows.
After cancelling 1-e the comparison is affine in e. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r : ℕ} {G : Family n} {H : Row n → ℝ}

def excessTest (b y e : ℝ) :=
  let d := 1/2-b
  let m := 1/2+d*(1-e)
  (3-2*y)/8*e+(1-(1-y)*(1-y/2))*(1-b)*(1-(1-b)*(1-e))/4+
    ((2-y)*m-d*e)*d-(1-b)*b

theorem violates {e : ℝ} (hr : 3 ≤ r) (he : 13/25 ≤ e) :
    0 < excessTest (lowWeight 3 r) (1/(r:ℝ)) e := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le he
  rw [Weights.three_eq]
  dsimp only [excessTest]
  push_cast
  field_simp
  ring_nf
  positivity

theorem excess_pos (p : Pair 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    0 ≤ excess r G H := by
  rw [← gap_mean (by omega : r ≤ n)]
  exact (avg_range (p.gap_prob (by omega))).1

theorem limit_formula (p : OnLine 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    let b := lowWeight 3 r
    let y := 1/(r:ℝ)
    let e := excess r G H
    Pay b y e - varLimit n 2 r e (mean (r-1) H) = excessTest b y e * (1-e) := by
  have t : 2 ≤ r := by omega
  dsimp only [varLimit,excessTest,Pay]
  rw [Weights.two_eq t,lift_eq (k := 2) le_rfl t pop,p.densities.2,upWeight]
  norm_num only [xParam,Nat.cast_ofNat]
  ring

theorem clique (p : Obstruction 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    excess r G H < 13/25 ∧ 33/125 < mean (r-1) H := by
  have u := sub_pos.mpr (p.nontrivial (by decide) (by omega)).1
  have a := sub_nonpos.mpr (pay_tests p.toOnLine hr pop).1
  rw [limit_formula p.toOnLine hr pop] at a
  have h : excess r G H < 13/25 := lt_of_not_ge fun he =>
    (not_lt_of_ge a) (mul_pos (violates hr he) u)
  refine ⟨h,?_⟩
  rw [p.densities.2,upWeight]
  have b := (Weights.four_bounds hr).2.1
  linarith only [h,mul_le_mul_of_nonneg_right b u.le]

theorem light (p : Obstruction 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    varLimit n 2 r (excess r G H) (mean (r-1) H) ≤ (1-excess r G H)/4 := by
  have t : 2 ≤ r := by omega
  obtain ⟨e,h⟩ := p.nontrivial (by decide) t
  have y : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have f : 0 ≤ 1-liftFactor n r := by
    rw [lift_eq (k := 2) le_rfl t pop]
    norm_num only [xParam,Nat.cast_ofNat]
    nlinarith only [y,(show (0:ℝ) ≤ 1/r by positivity),
      mul_nonneg (show (0:ℝ) ≤ 1/r by positivity)
        (sub_nonneg.mpr (by linarith only [y] : 1/(r:ℝ) ≤ 1))]
  have q : 0 ≤ 1-mean (r-1) H := sub_nonneg.mpr (avg_range fun Y _ => p.range Y).2
  have pos := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (lowWeight 2 r)) f) h.le) q
  dsimp only [varLimit]
  refine (sub_le_self _ pos).trans ?_
  rw [Weights.two_eq t]
  linarith only [sq_nonneg ((1/2-lowWeight 3 r)*(1-excess r G H))]

end Erdos1020.Slice.Ordered
end
end FileOppositeClique

/- Erdos1020General/OppositeEnergy.lean -/
section FileOppositeEnergy
/-! The first projection cannot disappear in the three-row induction.
The small-excess regime uses the new complement correlation estimate. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r : ℕ} {G : Family n} {H : Row n → ℝ} {e y b m L d : ℝ}

def minimum (e : ℝ) := 3/800+11/100*e

theorem small_num (hb : 3/7 ≤ b) (bb : b ≤ 4/9) (he : 0 ≤ e) (ee : e ≤ 1/8)
    (hm : m = 1/2+(1/2-b)*(1-e)) (hd : 0 ≤ d) (dd : d ≤ 3/5)
    (test : m^3 ≤ e/4+((1+2*m)*d+d^2)*(L+1/16)) : minimum e < L := by
  have lower : 79/144 ≤ m := by
    linarith only [hm,mul_le_mul (by linarith only [bb] : (1:ℝ)/18 ≤ 1/2-b)
      (by linarith only [ee] : (7:ℝ)/8 ≤ 1-e) (by norm_num) (by linarith only [bb])]
  have upper : m ≤ 4/7 := by
    linarith only [hm,mul_le_mul (by linarith only [hb] : 1/2-b ≤ 1/14)
      (sub_le_self 1 he) (by linarith only [ee]) (by norm_num)]
  have m3 := pow_le_pow_left₀ (by norm_num) lower 3
  have u := add_le_add (mul_le_mul (by linarith only [upper] : 1+2*m ≤ 15/7) dd hd
    (by norm_num)) (pow_le_pow_left₀ hd dd 2)
  have dp : 0 ≤ (1+2*m)*d+d^2 := by
    have : 0 ≤ m := by linarith only [lower]
    positivity
  by_contra! h
  have v : L+1/16 ≤ 7/400+1/16 := by unfold minimum at h; linarith only [h,ee]
  linarith only [m3,test,ee,mul_le_mul_of_nonneg_left v dp,
    mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ 7/400+1/16 by norm_num)]

theorem large_num (bb : b ≤ 4/9) (he : 1/8 ≤ e) (ee : e ≤ 13/25)
    (yy : y ≤ 1/3) (test : Pay b y e ≤ L + (1-e)/4/4) : minimum e < L := by
  have hi : 0 ≤ 1-e := by linarith only [ee]
  have delta : 1/18 ≤ 1/2-b := by linarith only [bb]
  have d0 : 0 ≤ 1/2-b := by linarith only [bb]
  have m : (1:ℝ)/2 ≤ 1/2+(1/2-b)*(1-e) := le_add_of_nonneg_right (mul_nonneg d0 hi)
  have t := mul_le_mul (mul_le_mul (by linarith only [yy] : 5/3 ≤ 2-y) m
    (by norm_num) (by linarith only [yy])) delta (by norm_num)
    (mul_nonneg (by linarith only [yy]) (by linarith only [m]))
  have a : 7/24*e+5/108 ≤ (3-2*y)/8*e+(2-y)*(1/2+(1/2-b)*(1-e))*(1/2-b) := by
    linarith only [t,mul_le_mul_of_nonneg_right yy (show 0 ≤ e by linarith only [he])]
  have q : minimum e < (1-e)*(7/24*e+5/108-1/16) := by
    unfold minimum
    linarith only [he,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ee)]
  dsimp only [Pay] at test
  linarith only [q,test,mul_le_mul_of_nonneg_left a hi]

theorem first (p : Obstruction 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    minimum (excess r G H) < lowWeight 3 r ^ 2 * energy 2 r G H := by
  have t : 2 ≤ r := by omega
  obtain ⟨hb,bb,_⟩ := Weights.four_bounds hr
  rcases le_total (excess r G H) (1/8) with he|he
  · have hm := p.test_average (by omega : r ≤ n)
    rw [upWeight,Weights.two_eq t,show (1:ℝ)-1/2=1/2 by norm_num] at hm
    exact small_num hb bb (excess_pos p.toPair hr pop) he hm
      (rate_pos t (by omega : r < n)).le (three_rates hr pop).2.2 (joint_lower p.toPair hr pop)
  have y : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have b := (pay_tests p.toOnLine hr pop).2
  exact large_num bb he (clique p hr pop).1.le y
    (b.trans (add_le_add_right (div_le_div_of_nonneg_right (light p hr pop)
      (show (0:ℝ) ≤ 4 by norm_num)) _))

theorem density_energy (p : Obstruction 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    eMin 3 r ≤ excess r G H ∧ excess r G H ≤ 61/100 ∧ 33/125 ≤ mean (r-1) H ∧
    1/1000 ≤ energy 2 r G H ∧ energy 2 r G H ≤ 9/4 ∧
    3/800+11/100*excess r G H ≤ lowWeight 3 r ^ 2 * energy 2 r G H := by
  have h := first p hr pop
  have t : 2 ≤ r := by omega
  have u := low_pos (k := 3) (by decide) t
  obtain ⟨hb,bb,_⟩ := Weights.four_bounds hr
  obtain ⟨l,q⟩ := clique p hr pop
  refine ⟨p.edge (by decide) t pop,by linarith only [l],q.le,?_,
    p.energy_cap (k := 2) le_rfl t (by omega) (by linarith only [hb]),h.le⟩
  apply le_of_mul_le_mul_left _ (pow_pos u 2)
  unfold minimum at h
  linarith only [h,excess_pos p.toPair hr pop,pow_le_pow_left₀ u.le bb 2]

end Erdos1020.Slice.Ordered
end
end FileOppositeEnergy

/- Erdos1020General/TraceComplete.lean -/
section FileTraceComplete
/-! All numerical prerequisites of the seven-region split follow from
the smaller chords. The remaining analytic inputs are the three-row
step and exclusion on the covered pieces. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem piFloor_min (hi : m ≤ 14) : 3/100 < (piFloor m:ℝ) := by
  unfold piFloor
  split
  · norm_num
  push_cast
  rw [lt_div_iff₀ (by positivity)]
  linarith only [show (m:ℝ) ≤ 14 by exact_mod_cast hi]

theorem exterior_small (hm : 3 ≤ m) (hi : m ≤ 14) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (o : Obstruction (m+1) r G H) (ls : LSStatement m (r-1)) :
    (piFloor m:ℝ) < exteriorAverage (m+1) r G H ∧
      (wFloor m (r-1):ℝ) < mass m r G H (ext n (m+1)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have p := initial (by omega) hr pop
  obtain ⟨X,hx,off⟩ := o.exterior
  have hit : ∃ Y ∈ G, Y ⊆ ext n (m+1) :=
    ⟨X,hx,fun i hi => mem_filter.mpr ⟨mem_univ _,off i hi⟩⟩
  exact p.small_window o.toOnLine ls hit hm hi

theorem small_certified : SmallExterior := by
  intro m r hm hi hr ls G H o
  exact ((piFloor_min hi).trans (exterior_small hm hi hr rfl o ls).1).le

theorem exterior_floors (hm : 3 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (o : Obstruction (m+1) r G H) (s : Smaller (m+1) r) :
    (piFloor m:ℝ) < exteriorAverage (m+1) r G H ∧
      (wFloor m (r-1):ℝ) < mass m r G H (ext n (m+1)) := by
  have a := s (by omega)
  rcases le_or_gt m 14 with hi | hi
  · exact exterior_small hm hi hr pop o a.2.2
  have p := initial (by omega) hr pop
  obtain ⟨X,hx,off⟩ := o.exterior
  have hit : ∃ Y ∈ G, Y ⊆ ext n (m+1) :=
    ⟨X,hx,fun i h => mem_filter.mpr ⟨mem_univ _,off i h⟩⟩
  have w := p.exterior_gap o.toOnLine hit hi a.1 a.2.1
  have ne : m ≠ 3 := by omega
  constructor
  · rw [piFloor,ite_eq_right ne]
    push_cast
    exact (exterior_large hi hr pop o a.1 a.2.1).2
  rw [wFloor,ite_eq_right ne]
  split
  · push_cast
    exact w.1
  push_cast
  exact w.2 (by omega)

theorem windows_certified : BoundsInput := windows_of_small small_certified

theorem reduction (three : ThreeExclusion) (pat : ThreePatterns.AtThree)
    (pieces : PieceInputs) : AnalyticInput :=
  by_pieces three pat windows_certified pieces

end Erdos1020.Slice.Traces
end
end FileTraceComplete

/- Erdos1020General/TriReduction.lean -/
section FileTriReduction
/-! One induction from graphs and complementary pairs. The only
inputs are the exclusions on the two lists of moment domains. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
open Domains Traces
variable {n r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem three_exterior (hr : 3 ≤ r) (pop : n = 3*r-1) (o : Obstruction 3 r G H) :
    1/25 < exteriorAverage 3 r G H ∧ 1/30 < mass 2 r G H (ext n 3) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have f := initial (by decide : 2 ≤ 2) hr pop
  obtain ⟨X,hx,off⟩ := o.exterior
  exact f.pair_gap o.toOnLine ⟨X,hx,fun i hi => mem_filter.mpr ⟨mem_univ _,off i hi⟩⟩

theorem three_window (hr : 3 ≤ r) (pop : n = 3*r-1) (o : Obstruction 3 r G H) :
    Window 3 r (coordinates 3 r G H) := by
  obtain ⟨lo,cap,_,v,w,_⟩ := Ordered.density_energy o hr pop
  have pi := (three_exterior hr pop o).1
  have le : 3/100 ≤ exteriorAverage 3 r G H := by linarith only [pi]
  exact ⟨lo,cap,v,w,le,(o.exterior_range le_rfl hr).2⟩

def ThreeFree (z : Region) (r : ℕ) : Prop :=
  3 ≤ r → LSStatement 3 (r-1) →
    ∀ (G : Family (3*r-1)) (H : Row (3*r-1) → ℝ), Obstruction 3 r G H →
      ¬ InRegion 3 r (coordinates 3 r G H) z

def ThreePieces : Prop := ∀ z, ThreeClaims (ThreeFree z) (tri z)

theorem covered_three (h : ThreePieces) (r : ℕ) (hr : 3 ≤ r)
    (lt : LSStatement 3 (r-1)) : Excludes 3 r := by
  intro G H o
  obtain ⟨z,hz⟩ := (three_window hr rfl o).some
  exact tri_complete (P := ThreeFree) h z r hr hr lt G H o hz

theorem ThreePieces.chord (h : ThreePieces) (r : ℕ) (hr : 2 ≤ r) : LSStatement 3 r := by
  induction r,hr using Nat.le_induction with
  | base => exact ls_graph 3 (by decide)
  | succ r hr ih =>
    have u : 2 ≤ 3 := by decide
    have v : 2 ≤ r+1 := by omega
    exact ((excludes_iff u v).mp (covered_three h _ (by omega) ih)).chord u v

theorem reduction_all (triples : ThreePieces) (pieces : PieceInputs) : AnalyticInput := by
  intro k r hk hr smaller
  rcases hk.eq_or_lt with rfl | hi
  · exact covered_three triples r hr (triples.chord _ (by omega))
  exact covered windows_certified pieces k r hi hr smaller

theorem sizes_from_pieces (triples : ThreePieces) (pieces : PieceInputs)
    (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  (reduction_all triples pieces).sizes n r k hr hk

theorem equality_from_pieces (triples : ThreePieces) (pieces : PieceInputs)
    {k : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  (reduction_all triples pieces).equality hk hr pop

end Erdos1020.Slice
end
end FileTriReduction

/- Erdos1020General/MarkTriple.lean -/
section FileMarkTriple
/-! A three-sample proof of the bound on the second covariance.
This pointwise inequality includes ties in either coordinate. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {α : Type*} {S : Finset α} {c g : α → ℝ} {a b d u v w z : ℝ}

def Aligned (S : Finset α) (c g : α → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, (c i ≤ c j ∧ g i ≤ g j) ∨ (c j ≤ c i ∧ g j ≤ g i)

def wedge (z a b d u v : ℝ) := (b-a)*(v-u)*(z+d-a-b)
def cycleCost (z a b d u v w : ℝ) :=
  wedge z a b d u v + wedge z b d a v w + wedge z d a b w u

theorem cycle_turn (z a b d u v w : ℝ) :
    cycleCost z a b d u v w = cycleCost z b d a v w u := by unfold cycleCost; ring

theorem cycle_reverse (z a b d u v w : ℝ) :
    cycleCost z a b d u v w = cycleCost z d b a w v u := by unfold cycleCost wedge; ring

theorem cycle_sorted (ab : a ≤ b) (bd : b ≤ d) (dz : d ≤ z) (uv : u ≤ v) (vw : v ≤ w) :
    0 ≤ cycleCost z a b d u v w := by
  have x := sub_nonneg.mpr ab
  have y := sub_nonneg.mpr bd
  have h := sub_nonneg.mpr (ab.trans bd)
  have f := sub_nonneg.mpr uv
  have g := sub_nonneg.mpr vw
  have t := sub_nonneg.mpr (uv.trans vw)
  have e : cycleCost z a b d u v w =
      (z-d)*((b-a)*(v-u)+(d-b)*(w-v)+(d-a)*(w-u)) +
      (w-u)*(b-a)^2 + (v-u)*(b-a)*(3*(d-b)+(b-a)) := by
    unfold cycleCost wedge
    ring
  rw [e]
  have p := sub_nonneg.mpr dz
  positivity

theorem Aligned.cycle (al : Aligned S c g) (cap : ∀ i ∈ S, c i ≤ z)
    (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ S) (k : α) (hk : k ∈ S) :
    0 ≤ cycleCost z (c i) (c j) (c k) (g i) (g j) (g k) := by
  have x := al i hi j hj
  have y := al j hj k hk
  have t := al k hk i hi
  rcases x with ⟨ij,uv⟩|⟨ji,vu⟩
  · rcases y with ⟨jk,vw⟩|⟨kj,wv⟩
    · exact cycle_sorted ij jk (cap k hk) uv vw
    rcases t with ⟨ki,wu⟩|⟨ik,uw⟩
    · rw [← cycle_turn]
      exact cycle_sorted ki ij (cap j hj) wu uv
    rw [cycle_reverse,← cycle_turn]
    exact cycle_sorted ik kj (cap j hj) uw wv
  rcases t with ⟨ki,wu⟩|⟨ik,uw⟩
  · rcases y with ⟨jk,vw⟩|⟨kj,wv⟩
    · rw [cycle_turn]
      exact cycle_sorted jk ki (cap i hi) vw wu
    rw [cycle_reverse]
    exact cycle_sorted kj ji (cap i hi) wv vu
  rw [cycle_reverse,cycle_turn]
  exact cycle_sorted ji ik (cap k hk) vu uw

def tripleMean (S : Finset α) (f : α → α → α → ℝ) :=
  avg S fun i => avg S fun j => avg S (f i j)

theorem triple_turn (S : Finset α) (f : α → α → α → ℝ) :
    tripleMean S (fun i j k => f j k i) = tripleMean S f := by
  unfold tripleMean
  rw [avg_swap]
  exact avg_congr fun j _ => avg_swap S S (fun i k => f j k i)

theorem triple_pos {f : α → α → α → ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, 0 ≤ f i j k+f j k i+f k i j) :
    0 ≤ tripleMean S f := by
  have p : 0 ≤ tripleMean S (fun i j k => f i j k+f j k i+f k i j) :=
    div_nonneg (sum_nonneg fun i hi => div_nonneg (sum_nonneg fun j hj =>
      div_nonneg (sum_nonneg fun k hk => h i hi j hj k hk)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  simp only [tripleMean,avg_add] at p
  have a := triple_turn S f
  have b := triple_turn S (fun i j k => f j k i)
  unfold tripleMean at a b ⊢
  linarith only [a,b,p]

end Erdos1020.Slice.Traces
end
end FileMarkTriple

/- Erdos1020General/MarkCovariance.lean -/
section FileMarkCovariance
/-! A covariance and its square-coordinate counterpart. The three
sample inequality gives a sharper bound than the pairwise slope test. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {α : Type*} {S : Finset α} {c g : α → ℝ} {a z : ℝ}

def pairCov (S : Finset α) (c g : α → ℝ) :=
  avg S (fun i => c i * g i) - avg S c * avg S g

theorem pair_double (ne : S.Nonempty) (c g : α → ℝ) :
    avg S (fun i => avg S (fun j => (c j-c i)*(g j-g i))) = 2*pairCov S c g := by
  simp only [pairCov,sub_mul,mul_sub,avg_sub,avg_mul_left,avg_mul_right,avg_const ne]
  ring

theorem Aligned.positive (al : Aligned S c g) (ne : S.Nonempty) : 0 ≤ pairCov S c g := by
  have t : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (c j-c i)*(g j-g i) := by
    intro i hi j hj
    rcases al i hi j hj with h|h
    · exact mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.1) (sub_nonpos.mpr h.2)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [← pair_double ne]
  exact div_nonneg (sum_nonneg fun i hi => div_nonneg (sum_nonneg (t i hi))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem Aligned.upper (al : Aligned S c g) (ne : S.Nonempty) (cap : ∀ i ∈ S, c i ≤ z) :
    pairCov S (fun i => c i^2) g ≤ (z+avg S c)*pairCov S c g := by
  let f i := (z+avg S c)*c i - c i^2
  let W i j k := wedge z (c i) (c j) (c k) (g i) (g j)
  have h : 0 ≤ tripleMean S W := triple_pos (al.cycle cap)
  have e (i j) : avg S (W i j) = (f j-f i)*(g j-g i) := by
    unfold W f wedge
    simp only [avg_mul_left,avg_sub,avg_add,avg_const ne]
    ring
  simp_rw [tripleMean,e,pair_double ne] at h
  simp only [pairCov,f,sub_mul,mul_assoc,avg_sub,avg_mul_left] at h
  unfold pairCov
  linarith only [h]

theorem Aligned.reflect (al : Aligned S c g) :
    Aligned S (fun i => -c i) (fun i => -g i) := by
  intro i hi j hj
  rcases al i hi j hj with h|h
  · exact Or.inr ⟨neg_le_neg h.1,neg_le_neg h.2⟩
  exact Or.inl ⟨neg_le_neg h.1,neg_le_neg h.2⟩

theorem mean_neg (S : Finset α) (c : α → ℝ) :
    avg S (fun i => -c i) = -avg S c := by rw [avg,avg,sum_neg_distrib,neg_div]

theorem Aligned.lower (al : Aligned S c g) (ne : S.Nonempty) (lo : ∀ i ∈ S, a ≤ c i) :
    (a+avg S c)*pairCov S c g ≤ pairCov S (fun i => c i^2) g := by
  have t := al.reflect.upper ne (fun i hi => neg_le_neg (lo i hi))
  simp only [pairCov,neg_sq,neg_mul,mul_neg,neg_neg,mean_neg] at t
  unfold pairCov
  linarith only [t]

def OrderedMoments (S : Finset α) (c g : α → ℝ) (a z : ℝ) :=
  0 ≤ pairCov S c g ∧
  (a+avg S c)*pairCov S c g ≤ pairCov S (fun i => c i^2) g ∧
  pairCov S (fun i => c i^2) g ≤ (z+avg S c)*pairCov S c g

theorem Aligned.moments (al : Aligned S c g) (ne : S.Nonempty) (lo : ∀ i ∈ S, a ≤ c i)
    (cap : ∀ i ∈ S, c i ≤ z) : OrderedMoments S c g a z :=
  ⟨al.positive ne,al.lower ne lo,al.upper ne cap⟩

end Erdos1020.Slice.Traces
end
end FileMarkCovariance

/- Erdos1020General/MarkSecant.lean -/
section FileMarkSecant
/-! A common secant for the selector at a row and at a label. The
argument uses both the mean failure t and the failure p at the last
mark. When there is one more role, b is its baseline cost. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {q k j m a d : ℕ} {b z t p v : ℝ}

def lineCost (m : ℕ) (b z t p : ℝ) :=
  ((m:ℝ)*(1-z)*t+((m:ℝ)*z-1-(m-1)*b)*p)/(m-1)

theorem line_equal (hm : 2 ≤ m) (b z t p : ℝ) :
    lineCost m b z t p = (1-b)*t -
      (1-b-m*(z-b)) * (xParam m/(1-xParam m)) * (p-t) := by
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  unfold lineCost xParam
  rw [show 1-1/(m:ℝ) = ((m:ℝ)-1)/m by field_simp]
  field_simp
  ring

theorem line_zero (hm : 2 ≤ m) (z t p : ℝ) :
    lineCost m 0 z t p = ((z-xParam m)*p+(1-z)*t)/(1-xParam m) := by
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  unfold lineCost xParam
  rw [show 1-1/(m:ℝ) = ((m:ℝ)-1)/m by field_simp]
  field_simp
  ring

theorem line_nonneg (hm : 2 ≤ m) (bz : b ≤ z) (z1 : z ≤ 1) (p0 : 0 ≤ p)
    (h : p ≤ m*t) : 0 ≤ lineCost m b z t p := by
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  refine div_nonneg ?_ g.le
  linarith only [mul_nonneg (sub_nonneg.mpr z1) (sub_nonneg.mpr h),
    mul_nonneg (mul_nonneg g.le (sub_nonneg.mpr bz)) p0]

theorem line_lower (hm : 2 ≤ m) (z1 : z ≤ 1) (h : (m:ℝ)-a ≤ m*t)
    (le : ((m:ℝ)-1)*v ≤ m-1-a+a*z) (b : ℝ) : v ≤ b+lineCost m b z t 1 := by
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  rw [← sub_le_iff_le_add',lineCost,le_div_iff₀ g]
  linarith only [le,mul_nonneg (sub_nonneg.mpr z1) (sub_nonneg.mpr h)]

theorem secant_strict (hm : 2 ≤ m) (room : m-1+j ≤ q)
    (lt : m-1 < k) (hd : d=1 ∨ d=2) (ha : a < m) :
    ((m:ℝ)-1)*response q k j a^d ≤ m-1-a+a*endpoint q j (m-1)^d := by
  have l : a ≤ m-1 := by omega
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have v := response_line l room lt
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at v
  let r := (a:ℝ)/(m-1)
  have r0 : 0 ≤ r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_one g).mpr (by
    linarith only [show (a:ℝ)+1 ≤ m by exact_mod_cast ha])
  have e : r*((m:ℝ)-1)=a := div_mul_cancel₀ _ g.ne'
  have h : response q k j a ≤ r*endpoint q j (m-1) + (1-r) := by
    apply le_of_mul_le_mul_left _ g
    linarith only [v,e,congrArg (· * endpoint q j (m-1)) e]
  have z := secant_power hd (response_bounds _ _ _ _).1 r0 (sub_nonneg.mpr r1) (by ring) h
  linarith only [mul_le_mul_of_nonneg_left z g.le,e,congrArg (· * endpoint q j (m-1)^d) e]

theorem endpoint_le (q j m : ℕ) : endpoint q j m ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.choose_le_choose j (Nat.sub_le q m)) (by positivity)

theorem endpoint_mono (h : a ≤ m) (q j : ℕ) : endpoint q j m ≤ endpoint q j a :=
  div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.choose_le_choose j (Nat.sub_le_sub_left h q)) (by positivity)

theorem endpoint_jump (hm : 2 ≤ m) (room : m+j ≤ q) :
    0 ≤ 1-endpoint q j m-m*(endpoint q j (m-1)-endpoint q j m) := by
  have e := response_line (Nat.sub_le m 1) room (Nat.lt_succ_self _)
  rw [response_eq (by omega) (by omega),Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at e
  linarith only [e]

end Erdos1020.Slice.Traces
end
end FileMarkSecant

/- Erdos1020General/MarkLast.lean -/
section FileMarkLast
/-! A fractional family needs only weak monotonicity on the marks.
On a miss of the positive support the last mark fails with weight one. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q m d s t : ℕ} {M T X : Row n} {i j : Fin n} {G : Family n} {f : Row n → ℝ}

structure Last (M : Row n) (i : Fin n) : Prop where
  mem : i ∈ M
  top : ∀ j ∈ M, j ≤ i

theorem has_last (hm : 1 ≤ M.card) : ∃ i, Last M i :=
  ⟨M.max' (card_pos.mp hm),max'_mem _ _,fun _ hj => le_max' _ _ hj⟩

def worst (i : Fin n) (f : Row n → ℝ) (X : Row n) := 1-f (insert i X)

def lastCost (s : ℕ) (i : Fin n) (f : Row n → ℝ) (T : Row n) :=
  avg (layer (s-1) T) (worst i f)

theorem Last.compare (l : Last M i) (dec : Decreasing f) (off : Disjoint M X)
    (hj : j ∈ M) : f (insert i X) ≤ f (insert j X) := by
  rcases (l.top j hj).eq_or_lt with rfl|e
  · exact le_rfl
  exact dec.compare e (disjoint_left.mp off hj) (disjoint_left.mp off l.mem)

theorem Last.amount (l : Last M i) (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (X : Row n) :
    worst i f X ≤ (M.card:ℝ)*failed M f X := by
  rw [failed,← K5M2.sum_eq_card_mul_avg]
  exact single_le_sum (f := fun j => 1-f (insert j X))
    (fun _ _ => sub_nonneg.mpr (rf _).2) l.mem

theorem Last.worst_le (l : Last M i) (dec : Decreasing f) (off : Disjoint M X) :
    failed M f X ≤ worst i f X := by
  rw [failed,← avg_const (show M.Nonempty from ⟨i,l.mem⟩) (worst i f X)]
  exact avg_mono fun j hj => sub_le_sub_left (l.compare dec off hj) _

theorem Last.full (l : Last M i) (dec : Decreasing f) (off : Disjoint M X)
    (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (df : ∀ Y, f Y ≤ ind G Y)
    (h : (accepts M G X).card < M.card) : worst i f X = 1 := by
  rw [worst,sub_eq_self]
  apply le_antisymm _ (rf _).1
  by_contra! a
  have eq : accepts M G X = M := by
    refine filter_true_of_mem fun j hj => ?_
    have e := (a.trans_le (l.compare dec off hj)).trans_le (df _)
    by_contra miss
    simp [ind,miss] at e
  rw [eq] at h
  exact h.false

theorem failure_count (hm : 1 ≤ M.card) (df : ∀ Y, f Y ≤ ind G Y) (X : Row n) :
    (M.card:ℝ)-(accepts M G X).card ≤ (M.card:ℝ)*failed M f X := by
  have a : failed M (ind G) X ≤ failed M f X :=
    avg_mono fun j _ => sub_le_sub_left (df _) _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))
  rw [failed_ind hm]
  have z : 0 < M.card := hm
  field_simp

theorem Last.refusal_price (l : Last M i) (dec : Decreasing f) (off : Disjoint M X)
    (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (df : ∀ Y, f Y ≤ ind G Y)
    (hm : 2 ≤ M.card) (room : M.card-1+X.card ≤ q) (hd : d=1 ∨ d=2) :
    exclude q M G X ^ d ≤ lineCost M.card 0 (endpoint q X.card (M.card-1)^d)
      (failed M f X) (worst i f X) := by
  have up : endpoint q X.card (M.card-1)^d ≤ 1 :=
    pow_le_one₀ (by unfold endpoint; positivity) (endpoint_le _ _ _)
  have size : (accepts M G X).card ≤ M.card := card_filter_le _ _
  rcases size.eq_or_lt with h|h
  · rw [exclude,response,ite_eq_left h,zero_pow (by omega : d ≠ 0)]
    exact line_nonneg hm (by unfold endpoint; positivity) up
      (sub_nonneg.mpr (rf _).2) (l.amount rf _)
  rw [l.full dec off rf df h]
  simpa only [zero_add,exclude] using line_lower hm up (failure_count (by omega) df X)
    (secant_strict hm room (by omega : M.card-1 < M.card) hd h) 0

theorem mean_line {α : Type*} (L : Finset α) (m : ℕ) (b z : ℝ) (u v : α → ℝ) :
    avg L (fun i => lineCost m b z (u i) (v i)) = lineCost m b z (avg L u) (avg L v) := by
  simp only [lineCost,div_eq_mul_inv,avg_mul_right,avg_add,avg_mul_left]

theorem Last.mean_refusal (l : Last M i) (dec : Decreasing f) (off : Disjoint M T)
    (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (df : ∀ Y, f Y ≤ ind G Y)
    (hm : 2 ≤ m) (sz : M.card=m) (room : m-1+(s-1) ≤ m*t-1) (hd : d=1 ∨ d=2) :
    avg (layer (s-1) T) (fun X => refusal m t M G X ^ d) ≤
      lineCost m 0 (endpoint (m*t-1) (s-1) (m-1)^d) (single s M f T) (lastCost s i f T) := by
  rw [single_mean,lastCost,← mean_line]
  refine avg_mono fun X hx => ?_
  obtain ⟨x,g⟩ := mem_powersetCard.mp hx
  simpa only [sz,g,refusal] using l.refusal_price dec (off.mono_right x) rf df (by omega)
    (by omega : M.card-1+X.card ≤ m*t-1) hd

end Erdos1020.Slice.Traces
end
end FileMarkLast

/- Erdos1020General/MarkSharp.lean -/
section FileMarkSharp
/-! Off an exterior label the baseline is the selector miss with all
ordinary marks accepted and the exterior role absent. Removing it
leaves exactly the same secant as for the main selector. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q m d s t : ℕ} {M T X : Row n} {i j : Fin n} {G : Family n} {f : Row n → ℝ}

theorem Last.sharp (l : Last M j) (dec : Decreasing f) (off : Disjoint M X)
    (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (df : ∀ Y, f Y ≤ ind G Y)
    (hm : 2 ≤ M.card) (room : M.card+X.card ≤ q) (hi : i ∉ M)
    (all : insert i X ∈ G → ∀ u ∈ M, insert u X ∈ G) :
    let b := endpoint q X.card M.card
    exclude q (insert i M) G X + b*f (insert i X) ≤
      b+lineCost M.card b (endpoint q X.card (M.card-1)) (failed M f X) (worst j f X) := by
  dsimp only
  have b0 : 0 ≤ endpoint q X.card M.card := by unfold endpoint; positivity
  have up := endpoint_le q X.card (M.card-1)
  have ok := line_nonneg hm (endpoint_mono (Nat.sub_le M.card 1) q X.card) up
    (sub_nonneg.mpr (rf _).2) (l.amount rf X)
  rw [exclude,card_insert_of_notMem hi]
  by_cases hit : insert i X ∈ G
  · have eq : accepts (insert i M) G X = insert i M := by
      refine filter_true_of_mem fun u h => ?_
      rcases mem_insert.mp h with rfl|a
      · exact hit
      exact all hit u a
    rw [eq,card_insert_of_notMem hi,response,ite_eq_left rfl,zero_add]
    exact (mul_le_of_le_one_right b0 (rf _).2).trans (le_add_of_nonneg_right ok)
  have eq : accepts (insert i M) G X = accepts M G X := by simp [accepts,filter_insert,hit]
  have z : f (insert i X) = 0 := le_antisymm (by simpa [ind,hit] using df (insert i X)) (rf _).1
  rw [eq,z,mul_zero,add_zero]
  have size : (accepts M G X).card ≤ M.card := card_filter_le _ _
  rcases size.eq_or_lt with h|h
  · rw [h,response_eq (Nat.lt_succ_self _) room]
    exact le_add_of_nonneg_right ok
  have u := secant_strict hm (by omega : M.card-1+X.card ≤ q)
    (by omega : M.card-1 < M.card+1) (Or.inl rfl : 1=1 ∨ 1=2) h
  simp only [pow_one] at u
  rw [l.full dec off rf df h]
  exact line_lower hm up (failure_count (by omega) df X) u _

theorem Last.sharp_mean (l : Last M j) (dec : Decreasing f) (dg : Decreasing (ind G))
    (rf : ∀ Y, 0 ≤ f Y ∧ f Y ≤ 1) (df : ∀ Y, f Y ≤ ind G Y) (hm : 2 ≤ M.card)
    (room : M.card+(s-1) ≤ (T.erase i).card) (ord : Earlier M T) (hi : i ∈ T) :
    let b := endpoint (T.erase i).card (s-1) M.card
    let z := endpoint (T.erase i).card (s-1) (M.card-1)
    avg (layer (s-1) (T.erase i)) (exclude (T.erase i).card (insert i M) G) +
      b*link s f T i ≤ b+lineCost M.card b z (single s M f (T.erase i))
        (lastCost s j f (T.erase i)) := by
  have ne := powersetCard_nonempty.mpr (show s-1 ≤ (T.erase i).card by omega)
  have off : i ∉ M := disjoint_right.mp ord.disjoint hi
  dsimp only
  rw [link,single_mean,lastCost,← mean_line,← avg_mul_left,← avg_add]
  conv_rhs => lhs; rw [← avg_const ne (endpoint (T.erase i).card (s-1) M.card)]
  rw [← avg_add]
  refine avg_mono fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have sep := ord.disjoint.mono_right (sub.trans (erase_subset _ _))
  have ok : insert i X ∈ G → ∀ u ∈ M, insert u X ∈ G := by
    intro hit u hu
    have x : i ∉ X := fun a => notMem_erase i T (sub a)
    by_contra miss
    have e := dg.compare (ord u hu i hi) (disjoint_left.mp sep hu) x
    norm_num [ind,hit,miss] at e
  simpa only [sz] using l.sharp dec sep rf df hm
    (by omega : M.card+X.card ≤ (T.erase i).card) off ok

end Erdos1020.Slice.Traces
end
end FileMarkSharp

/- Erdos1020General/MarkJump.lean -/
section FileMarkJump
/-! The exact first increments in the two secants after the removal
of one extra label. Parameter t is the new row size. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {q k j m a t : ℕ}

theorem endpoint_add (hm : 1 ≤ m) (room : m+j ≤ q) :
    (endpoint q j (m-1)-endpoint q j m)*((q:ℝ)-m+1-j) = endpoint q j m*j := by
  have b : q-(m-1) = q-m+1 := by omega
  have u := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq (q-m) j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : j ≤ q-m+1),
    Nat.cast_add,Nat.cast_sub (by omega : m ≤ q),Nat.cast_one] at u
  have v : (0:ℝ) < q.choose j := by exact_mod_cast Nat.choose_pos (show j ≤ q by omega)
  rw [endpoint,endpoint,b]
  field_simp
  linarith only [u]

def newUpper (m t : ℕ) := endpoint ((m+1)*t-1) t (m-1)
def newLower (m t : ℕ) := endpoint ((m+1)*t-1) (t-1) (m-1)

theorem step_room (hm : 2 ≤ m) (ht : 2 ≤ t) : m+t ≤ (m+1)*t-1 := by
  have := Nat.mul_le_mul_left m ht
  rw [Nat.succ_mul]
  omega

theorem upper_price_jump (hm : 2 ≤ m) (ht : 2 ≤ t) :
    m*(newUpper m t-failure (m+1) t) = failure (m+1) t/(1-1/(t:ℝ)) := by
  have r := step_room hm ht
  have e : endpoint ((m+1)*t-1) t m = failure (m+1) t := by
    rw [failure,endpoint,Nat.add_sub_cancel]
  have v := endpoint_add (by omega : 1 ≤ m) r
  rw [Nat.cast_sub (by omega : 1 ≤ (m+1)*t),Nat.cast_mul,Nat.cast_add,Nat.cast_one,e,← newUpper] at v
  have a : 0 < 1-1/(t:ℝ) := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr
    (by simpa using (show (1:ℝ) < t by exact_mod_cast (show 1 < t by omega))))
  rw [eq_div_iff a.ne']
  field_simp
  linarith only [v]

theorem lower_price_jump (hm : 2 ≤ m) (ht : 2 ≤ t) :
    m*(newLower m t-lowerFail (m+1) t) =
      lowerFail (m+1) t*(1-1/(t:ℝ))/(1-1/(t:ℝ)+xParam m*(1/t)) := by
  have r := step_room hm ht
  have e : endpoint ((m+1)*t-1) (t-1) m = lowerFail (m+1) t := endpoint_lower (by omega) ht
  have v := endpoint_add (by omega : 1 ≤ m) (by omega : m+(t-1) ≤ (m+1)*t-1)
  rw [Nat.cast_sub (by omega : 1 ≤ (m+1)*t),Nat.cast_mul,Nat.cast_add,Nat.cast_one,e,
    Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,← newLower] at v
  have a : 0 < 1-1/(t:ℝ) := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr
    (by simpa using (show (1:ℝ) < t by exact_mod_cast (show 1 < t by omega))))
  have g : 0 < 1-1/(t:ℝ)+xParam m*(1/t) :=
    add_pos a (mul_pos (x_pos hm) (by positivity))
  rw [eq_div_iff g.ne',xParam]
  field_simp
  linarith only [v]

theorem new_steps (hm : 2 ≤ m) (ht : 2 ≤ t) :
    0 ≤ 1-failure (m+1) t-m*(newUpper m t-failure (m+1) t) ∧
    0 ≤ 1-lowerFail (m+1) t-m*(newLower m t-lowerFail (m+1) t) := by
  have r := step_room hm ht
  have k : 2 ≤ m+1 := by omega
  have e : endpoint ((m+1)*t-1) (t-1) m = lowerFail (m+1) t := endpoint_lower k ht
  rw [← e]
  exact ⟨endpoint_jump hm r,endpoint_jump hm (by omega : m+(t-1) ≤ (m+1)*t-1)⟩

end Erdos1020.Slice.Traces
end
end FileMarkJump

/- Erdos1020General/MarkLinks.lean -/
section FileMarkLinks
/-! Both exterior link inequalities. We use a single lower bound for
the failure at the last mark after omission of the named point. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s t : ℕ} {M T : Row n} {i j : Fin n} {G : Family n} {H f : Row n → ℝ}
  {a b z u v w y : ℝ}

def siteCharge (m t : ℕ) (u v : ℝ) :=
  price (m+1) t*u+v

def siteGain (m t : ℕ) (G : Family n) (H : Row n → ℝ) (T : Row n) (i : Fin n) :=
  (1-lowerFail (m+1) t)*link (t+1) (ind G) T i+lowerFail (m+1) t*link t H T i

def sharpBill (m t : ℕ) (u v e h : ℝ) :=
  siteCharge m t (lineCost m (failure (m+1) t) (newUpper m t) u e)
    (lineCost m (lowerFail (m+1) t) (newLower m t) v h)

def coarseBill (m t : ℕ) (u v : ℝ) :=
  siteCharge m t ((1-failure (m+1) t)*u) ((1-lowerFail (m+1) t)*v)

theorem Frame.site_sharp (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (hi : i ∈ T) :
    siteGain m t G H T i ≤ sharpBill m t
      (single (t+1) M (ind G) (T.erase i)) (single t M H (T.erase i))
      (lastCost (t+1) j (ind G) (T.erase i)) (lastCost t j H (T.erase i)) := by
  have h := p.hr
  have ht : 2 ≤ t := by omega
  have a := p.hm
  have k : 2 ≤ m+1 := by omega
  have r : 2 ≤ M.card := by rwa [p.size]
  have z : (T.erase i).card = (m+1)*t-1 := by rw [card_erase_of_mem hi,p.pop,Nat.add_sub_cancel]
  have u := l.sharp_mean (decreasing_ind o.shifted) (decreasing_ind o.shifted)
    (ind_range G) (fun _ => le_rfl) r
    (by rw [p.size,z,Nat.add_sub_cancel]; exact step_room a ht : M.card+(t+1-1) ≤ (T.erase i).card)
    p.order hi
  have v := l.sharp_mean o.dec (dec_support o.dec) o.range o.dom r
    (by rw [p.size,z]; have := step_room a ht; omega : M.card+(t-1) ≤ (T.erase i).card) p.order hi
  have e : endpoint ((m+1)*t-1) t m = failure (m+1) t := rfl
  have f : endpoint ((m+1)*t-1) (t-1) m = lowerFail (m+1) t := endpoint_lower k ht
  dsimp only at u v
  have g := p.select_at o ls hi
  rw [Nat.add_sub_cancel,z,p.size,e,← newUpper] at u
  rw [z,p.size,f,← newLower] at v
  rw [Nat.add_sub_cancel,z] at g
  unfold siteGain sharpBill siteCharge
  linarith only [unprice k ht g,v,mul_le_mul_of_nonneg_left u (price_pos k ht).le,
    price_eq k ht,congrArg (· * link (t+1) (ind G) T i) (price_eq k ht)]

theorem line_increase (hm : 2 ≤ m) (z1 : z ≤ 1) (loss : 0 ≤ 1-b-m*(z-b))
    (h : u ≤ v) (d : y ≤ w) :
    lineCost m b z u w ≤ lineCost m b z v y := by
  have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr z1)
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  unfold lineCost
  refine div_le_div_of_nonneg_right ?_ g.le
  linarith only [mul_le_mul_of_nonneg_left h p,mul_le_mul_of_nonneg_left d loss]

theorem line_coarse (hm : 2 ≤ m) (loss : 0 ≤ 1-b-m*(z-b)) (h : u ≤ w) :
    lineCost m b z u w ≤ (1-b)*u := by
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  rw [lineCost,div_le_iff₀ g]
  linarith only [mul_le_mul_of_nonneg_left h loss]

theorem bill_inc (hm : 2 ≤ m) (ht : 2 ≤ t) {u' v' w' y' : ℝ}
    (hu : u ≤ u') (hv : v ≤ v') (hw : w' ≤ w) (hy : y' ≤ y) :
    sharpBill m t u v w y ≤ sharpBill m t u' v' w' y' :=
  add_le_add (mul_le_mul_of_nonneg_left
    (line_increase hm (endpoint_le _ _ _) (new_steps hm ht).1 hu hw)
    (price_pos (by omega) ht).le) (line_increase hm (endpoint_le _ _ _) (new_steps hm ht).2 hv hy)

theorem bill_coarse (hm : 2 ≤ m) (ht : 2 ≤ t) (hu : u ≤ w) (hv : v ≤ y) :
    sharpBill m t u v w y ≤ coarseBill m t u v :=
  add_le_add (mul_le_mul_of_nonneg_left (line_coarse hm (new_steps hm ht).1 hu)
    (price_pos (by omega) ht).le) (line_coarse hm (new_steps hm ht).2 hv)

end Erdos1020.Slice.Traces
end
end FileMarkLinks

/- Erdos1020General/MarkResponse.lean -/
section FileMarkResponse
/-! The mean and second moment below the secants used in the
three-by-three selector matrix. Use the actual fractional lower weights
in the prices, and the positive support in the selector. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m d t : ℕ} {M T : Row n} {i : Fin n} {G : Family n} {H : Row n → ℝ}

def refusalCap (m t d : ℕ) (M T : Row n) (i : Fin n) (G : Family n) (H : Row n → ℝ) :=
  Score m t
    (lineCost m 0 (failure m t ^ d) (single (t+1) M (ind G) T) (lastCost (t+1) i (ind G) T))
    (lineCost m 0 (lowerFail m t ^ d) (single t M H T) (lastCost t i H T))

theorem Frame.secants (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M i) (hd : d=1 ∨ d=2) :
    budget m t d M T G H ≤ refusalCap m t d M T i G H := by
  have h := p.hr
  have z : 2 ≤ t := by omega
  have r := ChordCut.room p.hm z (n := m*t-1) rfl
  have a := l.mean_refusal (decreasing_ind o.shifted) p.order.disjoint
    (ind_range G) (fun _ => le_rfl) p.hm p.size (by omega : m-1+(t+1-1) ≤ m*t-1) hd
  have b := l.mean_refusal o.dec p.order.disjoint o.range o.dom
    p.hm p.size (by omega : m-1+(t-1) ≤ m*t-1) hd
  rw [Nat.add_sub_cancel] at a
  rw [endpoint_lower p.hm z] at b
  exact add_le_add (mul_le_mul_of_nonneg_left a (up_nonneg p.hm z))
    (mul_le_mul_of_nonneg_left b (low_pos p.hm z).le)

theorem Frame.moment_bounds (p : Frame m (t+1) M T) (G : Family n) (H : Row n → ℝ) :
    0 ≤ budget m t 1 M T G H ∧ budget m t 1 M T G H ^ 2 ≤ budget m t 2 M T G H := by
  have hr := p.hr
  have ht : 2 ≤ t := by omega
  have s := p.room
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map e = T := map_orderEmbOfFin_univ _ _
  obtain ⟨x,y⟩ := pull_budget im m t M G H
  have l := (low_pos p.hm ht).le
  have u := up_nonneg p.hm ht
  constructor
  · rw [budget,Score]
    simp only [pow_one]
    exact add_nonneg (mul_nonneg u (div_nonneg (sum_nonneg fun _ _ => refusal_nn _ _ _ _ _)
      (Nat.cast_nonneg _))) (mul_nonneg l
      (div_nonneg (sum_nonneg fun _ _ => refusal_nn _ _ _ _ _) (Nat.cast_nonneg _)))
  rw [← x,← y,← sub_nonneg]
  exact TwoLayer.var_nn (by omega) l (by unfold upWeight at u; linarith) _ _

theorem Frame.last_bounds (p : Frame m (t+1) M T) (l : Last M i)
    {f : Row n → ℝ} (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (dec : Decreasing f) (s : ℕ) :
    xParam m*lastCost s i f T ≤ single s M f T ∧ single s M f T ≤ lastCost s i f T := by
  have h := p.hm
  rw [single_mean,lastCost,← avg_mul_left]
  refine ⟨avg_mono fun X hx => ?_,avg_mono fun X hx => l.worst_le dec
    (p.order.disjoint.mono_right (mem_powersetCard.mp hx).1)⟩
  have g := l.amount rf X
  rw [p.size] at g
  rw [xParam,one_div,inv_mul_le_iff₀ (by positivity)]
  exact g

end Erdos1020.Slice.Traces
end
end FileMarkResponse

/- Erdos1020General/MarkOmit.lean -/
section FileMarkOmit
/-! Omission of one exterior point.  The same two inequalities give
both the pointwise and the uniform versions of the link bounds. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s t : ℕ} {M T : Row n} {i j : Fin n} {G : Family n} {H f : Row n → ℝ}
  {a b : ℝ}

def omitProb (s : ℕ) (T : Row n) := 1-((s-1:ℕ):ℝ)/T.card

def hitCost (s : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) (i : Fin n) :=
  ((s-1:ℕ):ℝ)/T.card * link (s-1) (failed M f) T i

def afterCost (s : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) (a : ℝ) :=
  (single s M f T-a)/omitProb s T

def afterLast (s : ℕ) (j : Fin n) (f : Row n → ℝ) (T : Row n) :=
  (lastCost s j f T+omitProb s T-1)/omitProb s T

theorem omit_pos (hs : 2 ≤ s) (ht : s ≤ T.card) : 0 < omitProb s T := by
  have h : 0 < T.card := by omega
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast (show s-1 < T.card by omega)

theorem hit_nn (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (M T : Row n) (i : Fin n) :
    0 ≤ hitCost s M f T i :=
  mul_nonneg (by positivity) (avg_range fun X _ => failed_range rf M (insert i X)).1

theorem after_exact (hi : i ∈ T) (hs : 2 ≤ s) (ht : s ≤ T.card) (M : Row n) (f : Row n → ℝ) :
    single s M f (T.erase i) = afterCost s M f T (hitCost s M f T i) := by
  rw [afterCost,eq_div_iff (omit_pos hs ht).ne',single_mean,single_mean,
    condition hi (by omega : 1 ≤ s-1) (failed M f),hitCost,omitProb]
  ring

theorem after_le (hi : i ∈ T) (hs : 2 ≤ s) (ht : s ≤ T.card) (ha : a ≤ hitCost s M f T i) :
    single s M f (T.erase i) ≤ afterCost s M f T a := by
  rw [after_exact hi hs ht]
  exact div_le_div_of_nonneg_right (sub_le_sub_left ha _) (omit_pos hs ht).le

theorem last_after (hi : i ∈ T) (hs : 2 ≤ s) (ht : s ≤ T.card)
    (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (j : Fin n) :
    afterLast s j f T ≤ lastCost s j f (T.erase i) := by
  have v : link (s-1) (worst j f) T i ≤ 1 :=
    (avg_range fun X _ => show 0 ≤ worst j f (insert i X) ∧ worst j f (insert i X) ≤ 1 from
      ⟨sub_nonneg.mpr (rf _).2,sub_le_self _ (rf _).1⟩).2
  rw [afterLast,div_le_iff₀ (omit_pos hs ht),lastCost,lastCost,
    condition hi (by omega : 1 ≤ s-1) (worst j f),omitProb]
  linarith only [mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ ((s-1:ℕ):ℝ)/T.card by positivity)]

theorem Last.single_le (l : Last M j) (dec : Decreasing f) (off : Disjoint M T) (s : ℕ) :
    single s M f T ≤ lastCost s j f T := by
  rw [single_mean]
  exact avg_mono fun _ hx => l.worst_le dec (off.mono_right (mem_powersetCard.mp hx).1)

def bills (m t : ℕ) (M T : Row n) (j : Fin n) (G : Family n) (H : Row n → ℝ)
    (a b : ℝ) (sharp : Bool) :=
  let u := afterCost (t+1) M (ind G) T a
  let v := afterCost t M H T b
  if sharp then
    sharpBill m t u v (afterLast (t+1) j (ind G) T) (afterLast t j H T)
  else coarseBill m t u v

theorem Frame.site_bills (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (hi : i ∈ T)
    (ha : a ≤ hitCost (t+1) M (ind G) T i) (hb : b ≤ hitCost t M H T i) (sharp : Bool) :
    siteGain m t G H T i ≤ bills m t M T j G H a b sharp := by
  have hr := p.hr
  have ht : 2 ≤ t := by omega
  have hm := p.hm
  have r := p.room
  have q : t+1 ≤ T.card := by omega
  have z : t ≤ T.card := by omega
  have u := after_le hi (by omega) q ha
  have v := after_le hi ht z hb
  refine (p.site_sharp o l ls hi).trans ?_
  cases sharp
  · have off := p.order.disjoint.mono_right (erase_subset i T)
    refine (bill_coarse hm ht (l.single_le (decreasing_ind o.shifted) off (t+1))
      (l.single_le o.dec off t)).trans ?_
    have e : failure (m+1) t ≤ 1 := endpoint_le ((m+1)*t-1) t m
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr e)) (price_pos (by omega) ht).le)
      (mul_le_mul_of_nonneg_left v (sub_nonneg.mpr (lower_lt (by omega) ht).le))
  exact bill_inc hm ht u v (last_after hi (by omega) q (ind_range G) j)
    (last_after hi ht z o.range j)

theorem Frame.site_uniform (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (hi : i ∈ T) (sharp : Bool) :
    siteGain m t G H T i ≤ bills m t M T j G H 0 0 sharp :=
  p.site_bills o l ls hi (hit_nn (ind_range G) _ _ _ _) (hit_nn o.range _ _ _ _) sharp

theorem Frame.site_counted (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (hi : i ∈ T) (sharp : Bool) :
    siteGain m t G H T i ≤ bills m t M T j G H
      (hitCost (t+1) M (ind G) T i) (hitCost t M H T i) sharp :=
  p.site_bills o l ls hi le_rfl le_rfl sharp

end Erdos1020.Slice.Traces
end
end FileMarkOmit

/- Erdos1020General/MarkMono.lean -/
section FileMarkMono
/-! Insertion couples the two exterior layers with a fixed label,
including the singleton layers. Shifting compares a fixed mark with
the mean exterior success rate. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n k r s : ℕ} {M T : Row n} {i j : Fin n} {G : Family n} {H f : Row n → ℝ}

theorem insert_le (o : Pair k r G H) {A B : Row n} (ab : A ⊆ B)
    (sz : B.card = A.card+1) : H A ≤ ind G B := by
  obtain ⟨i,_,hi,rfl⟩ := one_more ab sz
  rcases le_or_gt (H A) 0 with z|z
  · exact z.trans (ind_range G _).1
  simpa only [ind,o.insert z hi,↓reduceIte] using (o.range A).2

theorem increase (o : Pair k r G H) (hr : 1 ≤ s) (ht : s ≤ T.card) :
    avg (layer (s-1) T) H ≤ avg (layer s T) (ind G) := by
  rw [← avg_inc_marginal ht (Nat.sub_le s 1)]
  refine avg_mono fun X hx => ?_
  have h := (mem_powersetCard.mp hx).2
  rw [← avg_const (powersetCard_nonempty.mpr (show s-1 ≤ X.card by omega)) (ind G X)]
  refine avg_mono fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  exact insert_le o sub (by omega)

theorem fixed_increase (o : Pair k r G H) (hs : 2 ≤ s) (ht : s-1 ≤ T.card) (hi : i ∉ T) :
    avg (layer (s-1-1) T) (fun Y => H (insert i Y)) ≤
      avg (layer (s-1) T) (fun X => ind G (insert i X)) := by
  rw [← avg_inc_marginal ht (Nat.sub_le (s-1) 1)]
  refine avg_mono fun X hx => ?_
  obtain ⟨xt,sx⟩ := mem_powersetCard.mp hx
  have ix : i ∉ X := fun h => hi (xt h)
  rw [← avg_const (powersetCard_nonempty.mpr (show s-1-1 ≤ X.card by omega)) (ind G (insert i X))]
  refine avg_mono fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  exact insert_le o (insert_subset_insert i sub) (by
    rw [card_insert_of_notMem ix,card_insert_of_notMem (show i ∉ Y from fun h => ix (sub h))]; omega)

theorem link_increase (o : Pair k r G H) (hs : 2 ≤ s) (ht : s ≤ T.card) (hi : i ∈ T) :
    link (s-1) H T i ≤ link s (ind G) T i :=
  fixed_increase o hs (by rw [card_erase_of_mem hi]; omega) (notMem_erase i T)

theorem last_increase (o : Pair k r G H) (hs : 2 ≤ s) (ht : s ≤ T.card) (hi : i ∉ T) :
    lastCost s i (ind G) T ≤ lastCost (s-1) i H T := by
  have e := fixed_increase o hs (by omega : s-1 ≤ T.card) hi
  unfold lastCost worst
  rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr (show s-1 ≤ T.card by omega)),
    avg_const (powersetCard_nonempty.mpr (show s-1-1 ≤ T.card by omega))]
  exact sub_le_sub_left e _

theorem single_increase (o : Pair k r G H) (hs : 2 ≤ s) (ht : s ≤ T.card) (off : Disjoint M T) :
    single s M (ind G) T ≤ single (s-1) M H T := by
  rw [single_mean,single_mean]
  unfold failed
  rw [avg_swap,avg_swap (layer (s-1-1) T)]
  exact avg_mono fun i hi => last_increase o hs ht (disjoint_left.mp off hi)

theorem last_ceiling (dec : Decreasing f) (ord : Earlier M T) (hi : i ∈ M)
    (hs : 1 ≤ s) (ht : s ≤ T.card) : lastCost s i f T ≤ 1-avg (layer s T) f := by
  rw [lastCost,← avg_inc_marginal ht (Nat.sub_le s 1),← avg_const
    (powersetCard_nonempty.mpr ht) 1,← avg_sub]
  refine avg_mono fun X hx => ?_
  obtain ⟨xt,sx⟩ := mem_powersetCard.mp hx
  have e : (layer (s-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const e (1-f X)]
  refine avg_mono fun Y hy => ?_
  obtain ⟨yx,sy⟩ := mem_powersetCard.mp hy
  obtain ⟨v,hv,vy,rfl⟩ := one_more yx (by omega : X.card = Y.card+1)
  have miss := disjoint_left.mp (ord.disjoint.mono_right xt) hi
  exact sub_le_sub_left (dec.compare (ord i hi v (xt hv)) (fun h => miss (mem_insert_of_mem h)) vy) 1

theorem last_range (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (i : Fin n) (T : Row n) :
    0 ≤ lastCost s i f T ∧ lastCost s i f T ≤ 1 :=
  avg_range fun _ _ => ⟨sub_nonneg.mpr (rf _).2,sub_le_self _ (rf _).1⟩

theorem single_range (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (M T : Row n) :
    0 ≤ single s M f T ∧ single s M f T ≤ 1 := by
  rw [single_mean]
  exact avg_range fun X _ => failed_range rf _ _

end Erdos1020.Slice.Traces
end
end FileMarkMono

/- Erdos1020General/MarkBudget.lean -/
section FileMarkBudget
/-! The exact gap below the point upper bound, including the correction
from the deleted rank. No matching assumption is needed here. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H f : Row n → ℝ}

def pointCap (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  inflation n r * (1-mean r (upperTest m r G H)) / lowWeight (m+1) r -
    inflation n r * lowWeight m r * (1/(r:ℝ)) * (1-mean (r-1) H) * siteScale n r /
      lowWeight (m+1) r

def upperDebit (m r : ℕ) := upWeight m r / lowWeight (m+1) r
def lowerDebit (m r : ℕ) := lowWeight m r * (1-xParam m*(1/(r:ℝ))) / lowWeight (m+1) r
def paidUpper (m r : ℕ) := upWeight m r / upWeight (m+1) r

def missSite (s : ℕ) (f : Row n → ℝ) (i : Fin n) :=
  site s (fun X => 1-f X) i

theorem missSite_eq (hn : r ≤ n) (f : Row n → ℝ) (i : Fin n) :
    missSite r f i = (r:ℝ)/n - site r f i := by
  have t := avg_coord (show r ≤ Fintype.card (Fin n) by simpa) i
  rw [Fintype.card_fin] at t
  unfold missSite site ip dot space atLabel
  simp only [sub_mul,one_mul,avg_sub,t]

theorem missSite_nn (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (r : ℕ) (i : Fin n) :
    0 ≤ missSite r f i :=
  div_nonneg (sum_nonneg fun X _ => mul_nonneg (sub_nonneg.mpr (rf X).2)
    (by unfold atLabel; split <;> norm_num)) (Nat.cast_nonneg _)

theorem debit_pos (hm : 2 ≤ m) (hr : 2 ≤ r) :
    0 < upperDebit m r ∧ 0 < lowerDebit m r ∧ 0 < paidUpper m r := by
  have k : 2 ≤ m+1 := by omega
  have v := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ r by exact_mod_cast hr)) (x_pos hm).le
  have d : 0 < 1-xParam m*(1/(r:ℝ)) := by linarith only [v,x_half hm]
  exact ⟨div_pos (up_pos hm hr) (low_pos k hr),
    div_pos (mul_pos (low_pos hm hr) d) (low_pos k hr),
    div_pos (up_pos hm hr) (up_pos k hr)⟩

theorem debit_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    paidUpper m r * price (m+1) r = upperDebit m r := by
  rw [paidUpper,price,upperDebit,div_mul_div_cancel₀ (up_pos (show 2 ≤ m+1 by omega) hr).ne']

theorem Frame.ext_eq (p : Frame m r M T) :
    extensions n r = (m:ℝ)*r := by
  have hr := p.hr
  have h := p.ground
  rw [Nat.succ_mul] at h
  have t : n+1=m*r+r := by omega
  have e : (n:ℝ)+1=(m:ℝ)*r+r := by exact_mod_cast t
  unfold extensions
  linarith only [e]

theorem cap_difference (hr : 1 ≤ r) (hn : r < n)
    (m : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    kap n r*(pointCap m r G H-label m r G H i) =
      ((r:ℝ)/n-site r (upperTest m r G H) i-lowWeight m r*(1-mean (r-1) H)/extensions n r)
        /lowWeight (m+1) r := by
  have u : 0 < n := by omega
  have v : 0 < (r:ℝ)/n := by positivity
  rw [pointCap,label_formula hr hn]
  dsimp only [siteMean]
  rw [← sub_div,← sub_div,← mul_div_assoc]
  congr 1
  have e := inflate_kap hr hn
  have b : (r:ℝ)/n*(1/r)*siteScale n r = 1/extensions n r := by
    unfold siteScale
    field_simp
  have t := congrArg (· * (site r (upperTest m r G H) i / ((r:ℝ)/n))) e
  rw [mul_div_cancel₀ _ v.ne'] at t
  rw [← e] at b
  linear_combination e - t - lowWeight m r*(1-mean (r-1) H)*b

theorem Frame.point_budget (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    kap n r*(pointCap m r G H-label m r G H i) =
      upperDebit m r * missSite r (ind G) i + lowerDebit m r * missSite (r-1) H i := by
  have h := p.hr
  have q := (off_size p.hm (by omega) p.ground).2.1
  have r1 : 1 ≤ r := by omega
  have pos := extensions_pos q.le
  have nz : 0 < n := by omega
  have e : xParam m*(1/(r:ℝ)) = 1/extensions n r := by
    rw [p.ext_eq,xParam,one_div,one_div,one_div,mul_inv]
  rw [cap_difference r1 q,upperDebit,lowerDebit,e,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← add_div,site_test,site_lift r1 q.le,missSite_eq q.le,missSite_eq (by omega : r-1 ≤ n),
    Nat.cast_sub r1,Nat.cast_one,upWeight]
  congr 1
  field_simp
  unfold extensions
  ring

end Erdos1020.Slice.Traces
end
end FileMarkBudget
