module

public import Vendor.Erdos1020General.Group13TraceExclusion
public import Vendor.Erdos1020General.Group11LabelFourth
public import Vendor.Erdos1020General.Group09CertSmall

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/LayerTest.lean -/
section FileLayerTest
/-! The squared selector inequality, valid with any lower endpoint
l of the window in the exterior mass. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n t m : ℕ} {a b d l : ℝ} {f g u v : Row n → ℝ}

def Swing (m : ℕ) (b p x y : ℝ) :=
  ∀ l : ℝ, l < 1 → l ≤ p → drift m*x ≤ m*b →
    p*(m*b-drift m*x)^2 ≤ (1-l)*allowance m^2*(y-x^2)

theorem Size.test (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) (f g : Row n → ℝ)
    (hu : Probability (t+1) u) (hv : Probability t v) (pos : 0 < mean2 (t+1) b u v)
    (h0 : ∀ X ∈ space (t+1) (Fin n), 0 < u X → m*b ≤ top m t b f g X)
    (h1 : ∀ X ∈ space t (Fin n), 0 < v X → m*b ≤ bottom m t b f g X) :
    Swing m b (mean2 (t+1) b u v) (mean2 t b f g) (size2 t b f g) := by
  intro l lt hl below
  have b0 : 0 ≤ b := by linarith
  have h := s.room
  let p := mean2 (t+1) b u v
  let w := top m t b f g
  let z := bottom m t b f g
  let x := mean2 t b f g
  have lo : (m:ℝ)*b*p ≤ dot2 (t+1) b u v w z := by
    have d := blend_mono b0 bb (dot_below hu h0) (dot_below hv h1)
    unfold p mean2 dot2 w z
    rw [Nat.add_sub_cancel]
    unfold blend at *
    linarith only [d]
  have low : 0 ≤ p*(m*b-drift m*x) := mul_nonneg pos.le (sub_nonneg.mpr below)
  have pay : p*(m*b-drift m*x) ≤ cov2 (t+1) b u v w z := by
    rw [cov2]
    have eq : mean2 (t+1) b w z = drift m*x := s.out_mean b f g
    rw [eq]
    change _ ≤ _ - p*_
    linarith only [lo]
  have a : 0 < p*(1-l) := mul_pos pos (sub_pos.mpr lt)
  have var := var_cap hu hv b0 bb hl
  have c := var_cost (by omega : t+1 ≤ n) b0 bb a var w z
  have e := (pow_le_pow_left₀ low pay 2).trans
    (c.trans (mul_le_mul_of_nonneg_left (s.operator hb bb two f g) a.le))
  rw [var2] at e
  apply le_of_mul_le_mul_left _ pos
  unfold p x at e
  linarith only [e]

theorem Swing.zero (h : Swing m b a d l) (pos : 0 ≤ a)
    (below : drift m*d ≤ m*b) :
    a*(m*b-drift m*d)^2 ≤ allowance m^2*(l-d^2) := by
  simpa only [sub_zero,one_mul] using h 0 zero_lt_one pos below

end Erdos1020.Slice.TwoLayer
end
end FileLayerTest

/- Erdos1020General/TraceAway.lean -/
section FileTraceAway
/-! The disjoint selector inequality holds off both exterior layers.
We use the full positive support for the lower family. This gives
the smaller cost, which will suffice for both moment bounds. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m t : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}

def refusal (m t : ℕ) (M : Row n) (G : Family n) := exclude (m*t-1) M G

def testOff (m t : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  Score m t (K t T (refusal m t M G) X)
    (K (t-1) T (refusal m t M (Positives H)) X)

theorem Frame.off_top (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (ls : LSStatement m t) (hx : X ∈ layer (t+1) T) (ok : X ∈ G) :
    lowWeight m t ≤ testOff m t M T G H X := by
  classical
  have hm := p.hm
  have ht := p.hr
  have ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have pop : (T \ X).card = m*t-1 := by
    rw [card_sdiff_of_subset sub,sz,p.pop,Nat.add_sub_cancel,Nat.succ_mul]
    omega
  have sep := p.order.disjoint
  have ux : Disjoint X (M ∪ (T \ X)) :=
    disjoint_union_right.mpr ⟨(sep.mono_right sub).symm,
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a⟩
  rw [testOff,K,K,refusal,refusal,← pop]
  apply selector (by omega) (by omega) pop p.size (sep.mono_right sdiff_subset)
    ls (completes_support o.pos_sub)
  rintro A ha subA ⟨L,inc,card,pair⟩
  apply (mem_filter.mp (o.pos_sub ha)).2.2
  rw [Nat.add_sub_cancel,← Nat.sub_add_cancel (by omega : 1 ≤ m)]
  apply Rigidity.matching_insert (F := G.filter fun B => Disjoint B A) (a := X) (mem_filter.mpr ⟨ok,ux.mono_right subA⟩)
    (card_pos.mp (by omega))
  refine ⟨L,fun B hb => ?_,card,pair⟩
  obtain ⟨good,d,out⟩ := mem_filter.mp (inc hb)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨good,d⟩,(ux.mono_right out).symm⟩

theorem Frame.off_bottom (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (ls : LSStatement m t) (hy : Y ∈ layer t T) (ok : 0 < H Y) :
    lowWeight m t ≤ testOff m t M T G H Y := by
  have ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have room := p.room
  have a : (T \ Y).card = T.card-t := by rw [card_sdiff_of_subset sub,sz]
  have z : 1+t ≤ (T \ Y).card := by omega
  have e : 1+(t-1) ≤ (T \ Y).card := by omega
  have ne := powersetCard_nonempty.mpr (show 1 ≤ (T \ Y).card by omega)
  rw [testOff,K,K,← avg_disj_marginal _ 1 t z,← avg_disj_marginal _ 1 (t-1) e,
    Score,← avg_mul_left,← avg_mul_left,← avg_add]
  nth_rw 1 [← avg_const ne (lowWeight m t)]
  refine avg_mono fun I hi => ?_
  obtain ⟨si,ci⟩ := mem_powersetCard.mp hi
  obtain ⟨i,rfl⟩ := card_eq_one.mp ci
  obtain ⟨it,iy⟩ := mem_sdiff.mp (si (mem_singleton_self i))
  have g : insert i Y ∈ layer (t+1) T :=
    mem_powersetCard.mpr ⟨insert_subset it sub,by rw [card_insert_of_notMem iy,sz]⟩
  have eq : (T \ Y) \ {i} = T \ insert i Y := by ext j; simp; tauto
  rw [eq]
  exact p.off_top o ls g (o.insert ok iy)

theorem refusal_nn (m t : ℕ) (M : Row n) (G : Family n) (X : Row n) :
    0 ≤ refusal m t M G X := (response_bounds _ _ _ _).1

end Erdos1020.Slice.Traces
end
end FileTraceAway

/- Erdos1020General/OppositeOrder.lean -/
section FileOppositeOrder
/-! Correlation inequalities on a uniform layer of an arbitrary subpopulation.
We condition on its smallest point and couple the conditional means by deletion. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r t : ℕ} {S T : Row n} {f g : Row n → ℝ} {a : Fin n}

def Left (S : Row n) (f : Row n → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → ∀ Z ⊆ S, i ∉ Z → j ∉ Z →
    f (insert j Z) ≤ f (insert i Z)

def Positive (S : Row n) (r : ℕ) :=
  ∀ f g : Row n → ℝ, Left S f → Left S g →
    avg (layer r S) f * avg (layer r S) g ≤
      avg (layer r S) (fun Z => f Z * g Z)

def Complementary (S : Row n) (r t : ℕ) :=
  ∀ f g : Row n → ℝ, Decreasing f → Decreasing g →
    avg (layer r S) (fun Z => f Z * g (S \ Z)) ≤
      avg (layer r S) f * avg (layer t S) g

theorem Left.restrict (h : Left S f) (ht : T ⊆ S) : Left T f :=
  fun i hi j hj lt Z hz => h i (ht hi) j (ht hj) lt Z (hz.trans ht)

theorem Left.insertFirst (h : Left S f) (ht : T ⊆ S) (ha : a ∈ S) (off : a ∉ T) :
    Left T (fun Z => f (insert a Z)) := by
  intro i hi j hj lt Z hz ui uj
  have ia : i ≠ a := by rintro rfl; exact off hi
  have ja : j ≠ a := by rintro rfl; exact off hj
  dsimp only
  rw [insert_comm a,insert_comm a]
  exact h i (ht hi) j (ht hj) lt _ (insert_subset ha (hz.trans ht))
    (by simp [ia,ui]) (by simp [ja,uj])

theorem Left.sites (h : Left (insert a T) f) (early : ∀ j ∈ T, a < j)
    (hr : 1 ≤ r) (ht : r ≤ T.card) :
    avg (layer r T) f ≤ avg (layer (r-1) T) (fun Z => f (insert a Z)) := by
  rw [← avg_inc_marginal ht (Nat.sub_le r 1)]
  refine avg_mono fun W hw => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hw
  have ne : (layer (r-1) W).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (f W)]
  refine avg_mono fun Z hz => ?_
  obtain ⟨zw,zc⟩ := mem_powersetCard.mp hz
  obtain ⟨j,hj,jn,e⟩ := Traces.one_more zw (by omega)
  have no : a ∉ Z := fun z => lt_irrefl a (early a (sub (zw z)))
  rw [← e]
  exact h a (mem_insert_self _ _) j (mem_insert_of_mem (sub hj)) (early j (sub hj)) Z
    ((zw.trans sub).trans (subset_insert _ _)) no jn

theorem mix {p u v x y a b : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hx : x ≤ u) (hy : y ≤ v)
    (ha : u*v ≤ a) (hb : x*y ≤ b) :
    (p*u+(1-p)*x)*(p*v+(1-p)*y) ≤ p*a+(1-p)*b := by
  linarith only [mul_le_mul_of_nonneg_left ha p0,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr p1),
    mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr p1))
      (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

theorem combine (off : a ∉ T) (early : ∀ j ∈ T, a < j) (hr : 1 ≤ r) (ht : r ≤ T.card)
    (small : Positive T (r-1)) (large : Positive T r) :
    Positive (insert a T) r := by
  intro f g hf hg
  rw [avg_insert T a off r hr,avg_insert T a off r hr,avg_insert T a off r hr]
  have lt : (r:ℝ) ≤ T.card+1 := by exact_mod_cast (show r ≤ T.card + 1 by omega)
  have sub := subset_insert a T
  have ha := mem_insert_self a T
  exact mix (by positivity) ((div_le_one (by positivity)).mpr lt)
    (hf.sites early hr ht) (hg.sites early hr ht)
    (small _ _ (hf.insertFirst sub ha off) (hg.insertFirst sub ha off))
    (large _ _ (hf.restrict sub) (hg.restrict sub))

theorem positive (S : Row n) (r : ℕ) (hr : r ≤ S.card) : Positive S r := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases h : r = 0
    · subst r
      intro f g _ _
      simp [avg,layer]
    by_cases top : r = S.card
    · subst r
      intro f g _ _
      simp [avg,layer]
    have ne : S.Nonempty := card_pos.mp (by omega)
    let i := S.min' ne
    have mem : i ∈ S := S.min'_mem ne
    have early (j) (hj : j ∈ S.erase i) : i < j :=
      lt_of_le_of_ne (S.min'_le j (mem_of_mem_erase hj)) (ne_of_mem_erase hj).symm
    have e := card_erase_of_mem mem
    have ss := erase_ssubset mem
    have a := combine (notMem_erase i S) early (show 1 ≤ r by omega) (by omega)
      (ih _ ss _ (by omega)) (ih _ ss _ (by omega))
    rwa [insert_erase mem] at a

theorem left_compl (S : Row n) (d : Decreasing g) :
    Left S (fun Z => 1-g (S \ Z)) := by
  intro i hi j hj lt Z _ ui uj
  have eq {a b : Fin n} (hb : b ∈ S) (ub : b ∉ Z) (nab : a ≠ b) :
      S \ insert a Z = insert b (((S \ Z).erase a).erase b) := by
    ext x
    by_cases h : x = b
    · subst x
      simp [hb,ub,nab.symm]
    simp [h,and_left_comm]
  dsimp only
  rw [eq hi ui lt.ne',eq hj uj lt.ne,erase_right_comm]
  exact sub_le_sub_left (d.compare lt (by simp) (by simp)) 1

theorem complementary (sz : r+t = S.card) : Complementary S r t := by
  intro f g hf hg
  have hf' : Left S f := fun _ _ _ _ lt _ _ => hf.compare lt
  have ne : (layer r S).Nonempty := powersetCard_nonempty.mpr (by omega)
  have h := positive S r (by omega) _ _ hf' (left_compl S hg)
  simp_rw [mul_sub,mul_one] at h
  rw [avg_sub,avg_const ne,complement sz g,avg_sub] at h
  linarith only [h]

end Erdos1020.Slice.Ordered
end
end FileOppositeOrder

/- Erdos1020General/OppositePair.lean -/
section FileOppositePair
/-! A partition into three blocks. A selected first block kills the product
on the remaining two. Otherwise the complement inequality bounds its mean. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n r : ℕ} {G : Family n} {H : Row n → ℝ} {X Z : Row n}

theorem Weights.two_eq (hr : 2 ≤ r) : lowWeight 2 r = 1/2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  apply inv_injective
  rw [← one_div,Weights.inv_b (by decide) (by omega),Weights.by_marks (m := 1) (by decide) (by omega)]
  norm_num [Weights.ratioM,prod_range_succ]
  ring_nf
  field_simp
  ring

namespace Ordered

def offProduct (r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  avg (layer r Xᶜ) fun Z => ind G Z * H (Xᶜ \ Z)

theorem disjoint_pair (p : Pair 3 r G H) (hr : 1 ≤ r) (hx : X ∈ G)
    (hz : Z ∈ G) (off : Z ⊆ Xᶜ) : H (Xᶜ \ Z) = 0 := by
  classical
  apply le_antisymm _ (p.range _).1
  apply le_of_not_gt
  intro good
  apply (mem_filter.mp (p.support _ good)).2.2
  have xz := subset_compl_iff_disjoint_left.mp off
  have ux : Disjoint X (Xᶜ \ Z) :=
    disjoint_left.mpr fun _ m t => (mem_compl.mp (mem_sdiff.mp t).1) m
  have uz : Disjoint Z (Xᶜ \ Z) :=
    disjoint_left.mpr fun _ m t => (mem_sdiff.mp t).2 m
  apply Rigidity.matching_insert (mem_filter.mpr ⟨hx,ux⟩)
    (card_pos.mp (by rw [p.uniform _ hx]; omega)) (k := 1)
  exact ⟨{Z},singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,uz⟩,xz.symm⟩),
    card_singleton _, by simp⟩

theorem product_zero (p : Pair 3 r G H) (hr : 1 ≤ r) (hx : X ∈ G) :
    offProduct r G H X = 0 := by
  unfold offProduct avg
  rw [sum_eq_zero, zero_div]
  intro Z hz
  by_cases a : Z ∈ G
  · rw [disjoint_pair p hr hx a (mem_powersetCard.mp hz).1,mul_zero]
  simp [ind,a]

theorem off_bound (p : Pair 3 r G H) (hr : 2 ≤ r) (pop : n = 3*r-1)
    (hx : X ∈ space r (Fin n)) :
    offProduct r G H X ≤
      (1-upperTest 2 r G H X)*(K r univ (upperTest 2 r G H) X)^2 := by
  have h := p.blend_prob hr 2 le_rfl _ hx
  by_cases selected : X ∈ G
  · rw [product_zero p (by omega) selected]
    exact mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg _)
  have miss : ind G X = 0 := by simp [ind,selected]
  have zero : nested (r-1) H X = 0 := le_antisymm
    ((p.lift (by omega) hx).2.trans_eq miss) (p.lift (by omega) hx).1
  have off : upperTest 2 r G H X = 0 := by simp [upperTest,blend,miss,zero]
  have size : r+(r-1) = Xᶜ.card := by
    rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hx).2]; omega
  rw [off,sub_zero,one_mul,K_test (by omega),Score,upWeight,Weights.two_eq hr]
  have w : offProduct r G H X ≤ K r univ (ind G) X * K (r-1) univ H X :=
    complementary size _ _ (decreasing_ind p.shifted) p.dec
  linarith only [w,sq_nonneg (K r univ (ind G) X - K (r-1) univ H X)]

-- Adapted to the Lean 4.36 elaborator.
theorem mean_product (hr : 2 ≤ r) (pop : n = 3*r-1)
    (G : Family n) (H : Row n → ℝ) :
    mean r (offProduct r G H) = ip r (ind G) (K r univ (nested (r-1) H)) := by
  unfold mean ip EMC.Spec.dot space offProduct
  simp only [Finset.compl_eq_univ_sdiff]
  refine (avg_disj_comm (univ : Row n) r r
    (fun X Z => ind G Z * H ((univ \ X) \ Z))).trans ?_
  refine avg_congr fun Z hz => ?_
  have size : r+(r-1) = (univ \ Z).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      (mem_powersetCard.mp hz).2]; omega
  have eq (X : Row n) : (univ \ X) \ Z = (univ \ Z) \ X := by
    ext i
    simp only [mem_sdiff, mem_univ, true_and, and_comm]
  have hk := K_nested (r := r) (S := univ) (X := Z) (by omega) H
  rw [avg_mul_left, hk]
  exact congrArg (fun v => ind G Z * v) ((avg_congr (A := layer r (univ \ Z))
    (f := fun X => H ((univ \ X) \ Z)) (g := fun X => H ((univ \ Z) \ X))
    (fun X _ => congrArg H (eq X))).trans (complement size H))

end Ordered
end Erdos1020.Slice
end
end FileOppositePair

/- Erdos1020General/TraceSwing.lean -/
section FileTraceSwing
/-! Apply the centred two-layer estimate on the actual exterior set. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m q t : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
  {e : Fin q ↪ Fin n}

def density (m t : ℕ) (T : Row n) (G : Family n) (H : Row n → ℝ) :=
  Score m t (avg (layer (t+1) T) (ind G)) (avg (layer t T) H)

def budget (m t d : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  Score m t (avg (layer t T) (fun X => refusal m t M G X ^ d))
    (avg (layer (t-1) T) (fun X => refusal m t M (Positives H) X ^ d))

theorem Frame.density_pos (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (hit : ∃ X ∈ G, X ⊆ T) : 0 < density m t T G H := by
  have hr := p.hr
  have hm := p.hm
  have h := p.mass_pos o hit
  have u : mass m (t+1) G H T ≤ avg (layer (t+1) T) (ind G) :=
    avg_mono fun X hx => (p.gain_range o hx).2
  exact add_pos_of_pos_of_nonneg (mul_pos (up_pos (by omega) (by omega)) (h.trans_le u))
    (mul_nonneg (low_pos (by omega) (by omega)).le (avg_range fun Y _ => o.range Y).1)

theorem pull_density (im : univ.map e = T) (m t : ℕ) (G : Family n) (H : Row n → ℝ) :
    TwoLayer.mean2 (t+1) (lowWeight m t) (pull e (ind G)) (pull e H) = density m t T G H := by
  rw [TwoLayer.mean2,mean_pull im,mean_pull im,Nat.add_sub_cancel]
  rfl

theorem pull_budget (im : univ.map e = T) (m t : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) :
    let f := pull e (refusal m t M G)
    let g := pull e (refusal m t M (Positives H))
    TwoLayer.mean2 t (lowWeight m t) f g = budget m t 1 M T G H ∧
      TwoLayer.size2 t (lowWeight m t) f g = budget m t 2 M T G H := by
  dsimp only
  constructor
  · simp only [TwoLayer.mean2,mean_pull im,budget,pow_one]
    rfl
  have norm (j : ℕ) (f : Row n → ℝ) :
      TwoLayer.norm j (pull e f) = avg (layer j T) (fun X => f X^2) := by
    rw [← mean_pull im]
    simp only [TwoLayer.norm,mean,ip,EMC.Spec.dot,pull,sq]
    rfl
  rw [TwoLayer.size2,norm,norm]
  rfl

theorem pull_test (im : univ.map e = T) (m t j : ℕ) (M : Row n)
    (G : Family n) (H : Row n → ℝ) (L : Family n) (X : Row q)
    (test : lowWeight m t ≤ testOff m t M T G H (X.map e)) :
    m*lowWeight m t ≤ TwoLayer.op m t j (lowWeight m t) (pull e (refusal m t M G))
      (pull e (refusal m t M (Positives H))) (pull e (refusal m t M L)) X := by
  rw [TwoLayer.op,TwoLayer.away,K_pull im,K_pull im]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left test (Nat.cast_nonneg _))
    (mul_nonneg (TwoLayer.damp_pos m).le ?_)
  exact div_nonneg (sum_nonneg fun _ _ => refusal_nn _ _ _ _ _) (Nat.cast_nonneg _)

theorem Frame.swing (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (ls : LSStatement m t) (hit : ∃ X ∈ G, X ⊆ T) :
    TwoLayer.Swing m (lowWeight m t) (density m t T G H)
      (budget m t 1 M T G H) (budget m t 2 M T G H) := by
  have hr := p.hr
  have hm := p.hm
  have v : 2 ≤ m := by omega
  have u : 2 ≤ t := by omega
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map e = T := map_orderEmbOfFin_univ _ _
  have s : TwoLayer.Size m t T.card := ⟨hm,u,p.pop⟩
  have b : lowWeight m t ≤ 1 := by
    have := up_nonneg v u
    unfold upWeight at this
    linarith
  have pos := p.density_pos o hit
  obtain ⟨x,y⟩ := pull_budget im m t M G H
  rw [← pull_density im] at pos ⊢
  rw [← x,← y]
  have two : m = 2 → lowWeight m t = 1/2 := by
    rintro rfl
    exact Weights.two_eq u
  refine s.test (Weights.third v u) b two _ _ (fun X _ => ind_range _ _) (fun X _ => o.range _)
    pos ?_ ?_
  · intro X hx selected
    have ok : X.map e ∈ G := by
      by_contra miss
      simp [pull,ind,miss] at selected
    exact pull_test im m t t M G H G X (p.off_top o ls (image_row im hx) ok)
  intro X hx selected
  exact pull_test im m t (t-1) M G H (Positives H) X (p.off_bottom o ls (image_row im hx) selected)

end Erdos1020.Slice.Traces
end
end FileTraceSwing

/- Erdos1020General/TraceMoments.lean -/
section FileTraceMoments
/-! First and second refusal moments from the line joining one and m
failures. A lower weight may be fractional. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q m s t a j d : ℕ} {M T X : Row n} {G : Family n} {f : Row n → ℝ} {c : ℝ}

theorem secant_power {u z l v : ℝ} (hd : d=1 ∨ d=2)
    (u0 : 0 ≤ u) (l0 : 0 ≤ l) (v0 : 0 ≤ v) (sz : l+v=1)
    (h : u ≤ l*z+v) : u^d ≤ l*z^d+v := by
  rcases hd with rfl | rfl
  · simpa only [pow_one] using h
  have p := mul_nonneg (mul_nonneg l0 v0) (sq_nonneg (z-1))
  refine (pow_le_pow_left₀ u0 h 2).trans ?_
  linarith only [p,congrArg (· * (l*z^2+v)) sz]

theorem response_power (hm : 2 ≤ m) (room : m-1+j ≤ q)
    (hd : d=1 ∨ d=2) (ha : a ≤ m)
    (upper : endpoint q j (m-1)^d ≤ c) (lower : 1 ≤ (m:ℝ)*c) :
    response q m j a ^ d ≤ ((m:ℝ)-a)*c := by
  rcases ha.eq_or_lt with rfl | lt
  · rw [response,ite_eq_left rfl,sub_self,zero_mul,zero_pow (by omega : d ≠ 0)]
  have l : a ≤ m-1 := by omega
  have p : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have v := response_line l room (show m-1 < m by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at v
  let r := (a:ℝ)/(m-1)
  have r0 : 0 ≤ r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_one p).mpr (by
    linarith only [show (a:ℝ)+1 ≤ m by exact_mod_cast lt])
  have e : r*((m:ℝ)-1)=a := div_mul_cancel₀ _ p.ne'
  have h : response q m j a ≤ r*endpoint q j (m-1) + (1-r) := by
    apply le_of_mul_le_mul_left _ p
    linarith only [v,e,congrArg (· * endpoint q j (m-1)) e]
  have z := secant_power hd (response_bounds _ _ _ _).1 r0 (sub_nonneg.mpr r1) (by ring) h
  linarith only [z,mul_le_mul_of_nonneg_left upper r0,
    mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr r1),congrArg (· * c) e]

theorem refusal_bound (hm : 2 ≤ m) (t : ℕ) (sz : M.card=m)
    (room : m-1+X.card ≤ m*t-1) (hd : d=1 ∨ d=2)
    (upper : endpoint (m*t-1) X.card (m-1)^d ≤ c) (lower : 1 ≤ (m:ℝ)*c)
    (df : ∀ Y, f Y ≤ ind G Y) :
    refusal m t M G X ^ d ≤ (m:ℝ)*c*failed M f X := by
  have ne : 0 < (m:ℝ) := by positivity
  have v : (accepts M G X).card ≤ m := (card_filter_le _ _).trans_eq sz
  have g : failed M (ind G) X ≤ failed M f X :=
    avg_mono fun i _ => sub_le_sub_left (df _) _
  have c0 : 0 ≤ c := le_of_mul_le_mul_left (by rw [mul_zero]; linarith only [lower]) ne
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (m:ℝ)*c))
  rw [failed_ind (by omega),refusal,exclude,sz]
  refine (response_power hm room hd v upper lower).trans_eq ?_
  field_simp

theorem refusal_moment (hm : 2 ≤ m) (t : ℕ) (sz : M.card=m)
    (room : m-1+(s-1) ≤ m*t-1) (hd : d=1 ∨ d=2)
    (upper : endpoint (m*t-1) (s-1) (m-1)^d ≤ c) (lower : 1 ≤ (m:ℝ)*c)
    (df : ∀ Y, f Y ≤ ind G Y) (T : Row n) :
    avg (layer (s-1) T) (fun X => refusal m t M G X ^ d) ≤ (m:ℝ)*c*single s M f T := by
  rw [single_mean,← avg_mul_left]
  refine avg_mono fun X hx => ?_
  have eq := (mem_powersetCard.mp hx).2
  exact refusal_bound hm t sz (by omega) hd (by rw [eq]; exact upper) lower df

end Erdos1020.Slice.Traces
end
end FileTraceMoments

/- Erdos1020General/TraceBudget.lean -/
section FileTraceBudget
/-! The singleton price controls both moments by the same calculation. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m t d : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {a c : ℝ}

theorem upper_price (hm : 2 ≤ m) (ht : 2 ≤ t) :
    price m (t+1) * lowerFail m (t+1) = (1-lowerFail m (t+1))*(1+1/(t:ℝ)) := by
  rw [← price_eq hm (by omega),fail_eq hm (by omega),Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem lower_price (hm : 2 ≤ m) (ht : 2 ≤ t) :
    retention m (t+1) * ((m:ℝ)+1/t) = m := by
  rw [retention,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp

theorem single_nn {f : Row n → ℝ} (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (M T : Row n) :
    0 ≤ single s M f T := by
  rw [single_mean]
  exact (avg_range fun X _ => failed_range h M X).1

def Tier (m t d : ℕ) (c : ℝ) :=
  upWeight m t * (m * max (failure m t ^ d) (1/(m:ℝ))) ≤
    c * ((1-lowerFail (m+1) (t+1))*(1+1/(t:ℝ))) ∧
  lowWeight m t * (m * max (lowerFail m t ^ d) (1/(m:ℝ))) * ((m:ℝ)+1/t) ≤
    c * (m * lowerFail (m+1) (t+1))

theorem Frame.budget_bound (p : Frame m (t+1) M T) (o : OnLine (m+1) (t+1) G H)
    (hd : d=1 ∨ d=2) (c0 : 0 ≤ c) (h : Tier m t d c) :
    budget m t d M T G H ≤ c * mass m (t+1) G H T := by
  have hm := p.hm
  have hr := p.hr
  have b : 2 ≤ m := by omega
  have u : 2 ≤ t := by omega
  have z : 0 < (m:ℝ) := by positivity
  have g : m-1+t ≤ m*t-1 := by have := ChordCut.room b u rfl; omega
  have a (v : ℝ) : 1 ≤ (m:ℝ) * max v (1/(m:ℝ)) := by
    exact (by rw [mul_one_div,div_self z.ne'] : 1 ≤ (m:ℝ)*(1/(m:ℝ))).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) z.le)
  have f := refusal_moment (s := t+1) (G := G) (f := ind G) b t p.size g hd
    (le_max_left (failure m t ^ d) (1/(m:ℝ))) (a _) (fun _ => le_rfl) T
  have l := refusal_moment (s := t) b t p.size (by omega) hd
    (by rw [endpoint_lower b u]; exact le_max_left (lowerFail m t ^ d) (1/(m:ℝ)))
    (a (lowerFail m t ^ d)) o.dom T
  obtain ⟨x,y⟩ := h
  rw [← upper_price (by omega) u] at x
  have d1 : lowWeight m t * (m * max (lowerFail m t ^ d) (1/(m:ℝ))) ≤
      c * (retention m (t+1) * lowerFail (m+1) (t+1)) := by
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1/t by positivity)
    refine y.trans_eq ?_
    have e := lower_price b u
    linarith only [congrArg (· * (c * lowerFail (m+1) (t+1))) e]
  have pay := mul_le_mul_of_nonneg_left (p.singletons o) c0
  rw [Nat.add_sub_cancel,mul_add] at pay
  refine le_trans ?_ pay
  rw [budget,Score]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left f (up_nonneg b u)).trans ?_
    rw [← mul_assoc,← mul_assoc c]
    exact mul_le_mul_of_nonneg_right x (single_nn (ind_range G) _ _ _)
  refine (mul_le_mul_of_nonneg_left l (low_pos b u).le).trans ?_
  rw [← mul_assoc,← mul_assoc c]
  exact mul_le_mul_of_nonneg_right d1 (single_nn o.range _ _ _)

theorem Frame.to_density (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (a1 : 1 ≤ a) (cost : 1-lowerFail (m+1) (t+1) ≤ a*upWeight m t) :
    mass m (t+1) G H T ≤ a*density m t T G H := by
  have ht := p.room
  have v := p.lower_mean o
  rw [Nat.add_sub_cancel] at v
  have l := mul_le_mul_of_nonneg_right cost (sub_nonneg.mpr v)
  have z := mul_le_mul_of_nonneg_right a1
    (avg_range (S := layer t T) fun X _ => o.range X).1
  rw [gain_mean (by omega),Nat.add_sub_cancel,density,Score,upWeight]
  rw [upWeight] at l
  linarith only [l,z]

end Erdos1020.Slice.Traces
end
end FileTraceBudget

/- Erdos1020General/TraceSign.lean -/
section FileTraceSign
/-! A single comparison at w=q covers both small-density exclusions.
Completing a square removes any monotonicity check in the mean. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
open TwoLayer
variable {n m t : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
  {a b d c j q u z l x y w p h : ℝ}

def Signs (a d u c j q : ℝ) :=
  let s := a-d*q*c
  0 < s ∧ u*(j-q*c^2) < s^2 ∧ u*c ≤ d*s

theorem positive_cost (r : Signs a d u c j q) (u0 : 0 ≤ u) (d0 : 0 ≤ d)
    (w0 : 0 < w) (c0 : 0 ≤ c) (small : w ≤ q) (h : x ≤ c*w) (limit : a ≤ b) :
    d*x ≤ b ∧ u*(j*w-x^2) < w*(b-d*x)^2 := by
  let s := a-d*q*c
  have t : 0 ≤ q*c-x := sub_nonneg.mpr (h.trans
    ((mul_le_mul_of_nonneg_left small c0).trans_eq (mul_comm _ _)))
  have dt := mul_nonneg d0 t
  change 0 < s ∧ u*(j-q*c^2) < s^2 ∧ u*c ≤ d*s at r
  have bot : s+d*(q*c-x) ≤ b-d*x := by unfold s; linarith only [limit]
  have pos := add_nonneg r.1.le dt
  refine ⟨sub_nonneg.mp (pos.trans bot),?_⟩
  have rise : s^2+2*s*(d*(q*c-x)) ≤ (b-d*x)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ pos bot 2)
    linarith only [sq_nonneg (d*(q*c-x))]
  have main := mul_lt_mul_of_pos_left r.2.1 w0
  have slope := mul_le_mul_of_nonneg_left r.2.2 (mul_nonneg w0.le t)
  have tail := mul_nonneg u0 (add_nonneg (sq_nonneg (x-w*c))
    (mul_nonneg (mul_nonneg w0.le (sq_nonneg c)) (sub_nonneg.mpr small)))
  linarith only [main,slope,tail,mul_le_mul_of_nonneg_left rise w0.le]

theorem single_test (sg : Signs (m*z) (drift m) (allowance m^2*a) c j q)
    (s : Swing m b p x y) (p0 : 0 ≤ p) (w0 : 0 < w) (a1 : 1 ≤ a)
    (cost : w ≤ a*p) (c0 : 0 ≤ c) (first : x ≤ c*w) (second : y ≤ j*w)
    (lb : z ≤ b) : q < w := by
  by_contra! h
  have a0 : 0 ≤ a := by linarith
  have e := positive_cost sg (by positivity) (by unfold drift; exact add_nonneg (Nat.cast_nonneg _) (damp_pos _).le) w0 c0 h first
    (mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg _))
  have top := mul_le_mul_of_nonneg_left (s.zero p0 e.1) a0
  have bottom := mul_le_mul_of_nonneg_right cost (sq_nonneg ((m:ℝ)*b-drift m*x))
  have last := mul_le_mul_of_nonneg_left second (mul_nonneg (sq_nonneg (allowance m)) a0)
  linarith only [top,bottom,last,e.2]

theorem Frame.small_sign (p : Frame m (t+1) M T) (o : OnLine (m+1) (t+1) G H)
    (ls : LSStatement m t) (hit : ∃ X ∈ G, X ⊆ T)
    (sg : Signs (m*z) (drift m) (allowance m^2*a) c j q)
    (a1 : 1 ≤ a) (cost : 1-lowerFail (m+1) (t+1) ≤ a*upWeight m t)
    (c0 : 0 ≤ c) (h1 : Tier m t 1 c) (j0 : 0 ≤ j) (h2 : Tier m t 2 j)
    (lb : z ≤ lowWeight m t) (hp : a*l ≤ q) (hw : h ≤ q) :
    l < density m t T G H ∧ h < mass m (t+1) G H T := by
  have s := p.swing o.toPair ls hit
  have w := p.to_density o.toPair a1 cost
  have g := single_test sg s (p.density_pos o.toPair hit).le (p.mass_pos o.toPair hit)
    a1 w c0 (p.budget_bound o (.inl rfl) c0 h1) (p.budget_bound o (.inr rfl) j0 h2) lb
  exact ⟨lt_of_mul_lt_mul_left (hp.trans_lt (g.trans_le w)) (by linarith),hw.trans_lt g⟩

end Erdos1020.Slice.Traces
end
end FileTraceSign

/- Erdos1020General/TraceTable.lean -/
section FileTraceTable
/-! Exact rational data for ranks two through seven, and one interval
for all ranks at least eight, for each of the twelve small role counts. -/

namespace Erdos1020.Slice.Traces

structure Cell where
  bl : ℚ
  bh : ℚ
  d : ℚ
  f : ℚ
  el : ℚ
  eh : ℚ
  yl : ℚ
  yh : ℚ

def finiteF (m t : ℕ) : ℚ :=
  (((m*t-1)-(m-1)).descFactorial (t-1):ℚ)/(m*t-1).descFactorial (t-1)

def limitF (m : ℕ) : ℚ := 1/(1+1/((m-1:ℕ):ℚ))^(m-1)

def cell (m t : ℕ) : Cell :=
  let f := finiteF m t
  let e := finiteF (m+1) (t+1)
  let y := 1/(t:ℚ)
  if t=8 then
    let l := limitF m
    ⟨if m=3 then 3/7 else (1-y)*l/(1-y*l),l,l,f,limitF (m+1),e,0,y⟩
  else
    let d := (1-y)*f
    let b := d/(1-y*f)
    ⟨b,b,d,f,e,e,y,y⟩

def piFloor (m : ℕ) : ℚ := if m=3 then 1/25 else 1/(2*((m:ℚ)+1))
def wFloor (m t : ℕ) : ℚ := if m=3 then 1/30 else if t<4 then 1/25 else 1/20
def amp (m : ℕ) : ℚ := if m=3 then 1 else 3/4

def Cell.factor (v : Cell) := max 1 ((1-v.el)/(1-v.bh))

def Cell.cost (v : Cell) (m h : ℕ) :=
  max ((1-v.bl)*(m*max (v.d^h) (1/(m:ℚ)))/((1-v.eh)*(1+v.yl)))
    (v.bh*(m*max (v.f^h) (1/(m:ℚ)))*(m+v.yh)/(m*v.el))

def Cell.priced (v : Cell) (m h : ℕ) (c : ℚ) : Prop :=
  0 ≤ c ∧
  (1-v.bl)*(m*max (v.d^h) (1/(m:ℚ))) ≤ c*((1-v.eh)*(1+v.yl)) ∧
  v.bh*(m*max (v.f^h) (1/(m:ℚ)))*(m+v.yh) ≤ c*(m*v.el)

instance (v : Cell) (m h : ℕ) (c : ℚ) : Decidable (v.priced m h c) := by
  unfold Cell.priced; infer_instance

def Cell.check (v : Cell) (m t : ℕ) : Prop :=
  let a := v.factor
  let c := v.cost m 1
  let j := v.cost m 2
  let q := max (a*piFloor m) (wFloor m t)
  let d := (m:ℚ)+1/2
  let u := amp m ^ 2 * a
  let s := m*v.bl-d*q*c
  1 ≤ a ∧ 1-v.el ≤ a*(1-v.bh) ∧ v.priced m 1 c ∧ v.priced m 2 j ∧
    0 < s ∧ u*(j-q*c^2) < s^2 ∧ u*c ≤ d*s

instance (v : Cell) (m t : ℕ) : Decidable (v.check m t) := by
  unfold Cell.check; dsimp only; infer_instance

set_option maxHeartbeats 4000000 in
theorem signs_table {m t : ℕ} (hm : 3 ≤ m) (um : m ≤ 14) (ht : 2 ≤ t) (ut : t ≤ 8) :
    (cell m t).check m t := by
  interval_cases m <;> interval_cases t <;> decide +kernel

end Erdos1020.Slice.Traces
end FileTraceTable

/- Erdos1020General/TraceEnclose.lean -/
section FileTraceEnclose
/-! Interpretation of the table. The last column traps the entire
unbounded rank range using the limiting avoidance probability. -/

noncomputable section
namespace Erdos1020.Slice.Traces
variable {m t : ℕ}

theorem finiteF_eq (hm : 2 ≤ m) (ht : 2 ≤ t) :
    (finiteF m t:ℝ) = lowerFail m t := by
  rw [finiteF,lower_eq hm ht,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  exact mul_div_mul_left _ _ (by positivity)

theorem limitF_le (hm : 2 ≤ m) (ht : 2 ≤ t) :
    (limitF m:ℝ) ≤ lowerFail m t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [limitF,Nat.succ_sub_one]
  push_cast
  exact lower_limit (by omega) ht

theorem limitF_upper (hm : 3 ≤ m) (ht : 3 ≤ t) :
    lowWeight m t ≤ (limitF m:ℝ) := by
  rcases hm.eq_or_lt with rfl | l
  · exact (Weights.four_bounds ht).2.1.trans_eq (by norm_num [limitF])
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [limitF,Nat.succ_sub_one]
  push_cast
  exact Weights.upper_limit (by omega) (by omega)

theorem beta_eq (hm : 2 ≤ m) (ht : 2 ≤ t) :
    lowWeight m t = (1-1/(t:ℝ))*lowerFail m t/(1-1/(t:ℝ)*lowerFail m t) := by
  rw [lowWeight,fail_eq hm ht]
  congr 1
  unfold lowerFail
  ring

theorem beta_le_of_le {f u y z : ℝ} (f0 : 0 ≤ f) (le : f ≤ u) (u1 : u < 1)
    (yy : y ≤ z) (z1 : z ≤ 1) :
    (1-z)*f/(1-z*f) ≤ (1-y)*u/(1-y*u) := by
  have a : 0 < 1-z*f := sub_pos.mpr ((mul_le_of_le_one_left f0 z1).trans_lt (le.trans_lt u1))
  have b : 0 < 1-y*u := sub_pos.mpr ((mul_le_of_le_one_left (f0.trans le) (yy.trans z1)).trans_lt u1)
  rw [div_le_div_iff₀ a b]
  linarith only [mul_nonneg (sub_nonneg.mpr z1) (sub_nonneg.mpr le),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr yy) (f0.trans le)) (sub_nonneg.mpr (le.trans u1.le))]

theorem failure_le_weight (hm : 2 ≤ m) (ht : 2 ≤ t) : failure m t ≤ lowWeight m t := by
  rw [beta_eq hm ht,← fail_eq hm ht]
  have lt : 0 < 1-1/(t:ℝ)*lowerFail m t :=
    sub_pos.mpr ((mul_le_of_le_one_left (lower_pos hm ht).le
      ((one_div_le_one_div_of_le zero_lt_one (show (1:ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega))).trans
        (by norm_num))).trans_lt (lower_lt hm ht))
  rw [le_div_iff₀ lt]
  exact mul_le_of_le_one_right (failure_pos hm ht).le
    (sub_le_self _ (mul_nonneg (by positivity) (lower_pos hm ht).le))

structure Cell.Encloses (v : Cell) (m t : ℕ) : Prop where
  bl : (v.bl:ℝ) ≤ lowWeight m t
  bh : lowWeight m t ≤ (v.bh:ℝ)
  d : failure m t ≤ (v.d:ℝ)
  f : lowerFail m t ≤ (v.f:ℝ)
  el : (v.el:ℝ) ≤ lowerFail (m+1) (t+1)
  eh : lowerFail (m+1) (t+1) ≤ (v.eh:ℝ)
  yl : (v.yl:ℝ) ≤ 1/(t:ℝ)
  yh : 1/(t:ℝ) ≤ (v.yh:ℝ)
  yn : 0 ≤ (v.yl:ℝ)

theorem actual_cell (hm : 3 ≤ m) (ht : 2 ≤ t) (u : t < 8) : (cell m t).Encloses m t := by
  have h : 2 ≤ m := by omega
  unfold cell
  simp only [ite_eq_right u.ne]
  constructor <;> push_cast
  all_goals try
    simp only [finiteF_eq h ht,finiteF_eq (by omega : 2 ≤ m+1) (by omega : 2 ≤ t+1),
      fail_eq h ht,beta_eq h ht]
  all_goals first | exact le_rfl | positivity

theorem last_cell (hm : 3 ≤ m) (ht : 8 ≤ t) : (cell m 8).Encloses m t := by
  have h : 2 ≤ m := by omega
  have s : 2 ≤ t := by omega
  have k : 2 ≤ m+1 := by omega
  have f := limitF_le h s
  have b := limitF_upper hm (by omega : 3 ≤ t)
  have y : 1/(t:ℝ) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht)
  unfold cell
  simp only [ite_true]
  refine ⟨?_,b,(failure_le_weight h s).trans b,?_,limitF_le k (by omega),?_,?_,?_,?_⟩
  · split
    · subst m
      push_cast
      exact (Weights.four_bounds (by omega)).1
    push_cast
    rw [beta_eq h s]
    exact beta_le_of_le (by unfold limitF; positivity) f (lower_lt h s) y (by norm_num)
  · rw [finiteF_eq h (by decide : 2 ≤ 8)]
    exact lower_mono h (by decide) ht
  · rw [finiteF_eq k (by decide : 2 ≤ 8+1)]
    exact lower_mono k (by decide) (by omega)
  · push_cast; positivity
  · push_cast; exact y
  · norm_num

theorem table_encloses (hm : 3 ≤ m) (ht : 2 ≤ t) : (cell m (min t 8)).Encloses m t := by
  rcases lt_or_ge t 8 with b | b
  · rw [min_eq_left b.le]; exact actual_cell hm ht b
  rw [min_eq_right b]; exact last_cell hm b

end Erdos1020.Slice.Traces
end
end FileTraceEnclose

/- Erdos1020General/TraceWindow.lean -/
section FileTraceWindow
/-! Move the two price comparisons and the final signs from the
rational endpoints to every actual layer. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
open TwoLayer
variable {n m t h : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
  {v : Cell} {c : ℚ}

theorem multistep {b b' f f' : ℝ} (m h : ℕ) (b0 : 0 ≤ b) (bb : b ≤ b')
    (f0 : 0 ≤ f) (ff : f ≤ f') :
    b*(m*max (f^h) (1/(m:ℝ))) ≤ b'*(m*max (f'^h) (1/(m:ℝ))) := by
  apply mul_le_mul bb _ (by positivity) (b0.trans bb)
  exact mul_le_mul_of_nonneg_left (max_le_max (pow_le_pow_left₀ f0 ff h) le_rfl) (Nat.cast_nonneg _)

theorem Cell.Encloses.tier (s : v.Encloses m t) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (test : v.priced m h c) : 0 ≤ (c:ℝ) ∧ Tier m t h c := by
  obtain ⟨c0,g,l⟩ := test
  have a : 0 ≤ (c:ℝ) := by exact_mod_cast c0
  have x := (Rat.cast_le (K := ℝ)).mpr g
  have y := (Rat.cast_le (K := ℝ)).mpr l
  push_cast [Rat.cast_max] at x y
  have b := low_pos hm ht
  have f := lower_pos hm ht
  refine ⟨a,?_,?_⟩
  · have u := multistep m h (up_nonneg hm ht) (sub_le_sub_left s.bl 1)
      (failure_pos hm ht).le s.d
    refine u.trans (x.trans (mul_le_mul_of_nonneg_left ?_ a))
    exact mul_le_mul (sub_le_sub_left s.eh 1) (add_le_add_right s.yl 1)
      (add_nonneg zero_le_one s.yn) (sub_nonneg.mpr (lower_lt (by omega) (by omega)).le)
  have w := multistep m h b.le s.bh f.le s.f
  refine le_trans (mul_le_mul w (add_le_add_right s.yh (m:ℝ)) (by positivity)
    (le_trans (by positivity) w)) (y.trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s.el (Nat.cast_nonneg _)) a

theorem amp_cast (m : ℕ) (hm : 3 ≤ m) : (amp m:ℝ) = allowance m := by
  rw [allowance_eq hm]
  by_cases e : m=3 <;> simp [amp,e]

theorem Frame.small_window (p : Frame m (t+1) M T) (o : OnLine (m+1) (t+1) G H)
    (ls : LSStatement m t) (hit : ∃ X ∈ G, X ⊆ T) (hm : 3 ≤ m) (hi : m ≤ 14) :
    (piFloor m:ℝ) < density m t T G H ∧ (wFloor m t:ℝ) < mass m (t+1) G H T := by
  have hr := p.hr
  have ht : 2 ≤ t := by omega
  have s := table_encloses hm ht
  have a := signs_table hm hi (show 2 ≤ min t 8 by omega) (by omega)
  let v := cell m (min t 8)
  let q := max (v.factor*piFloor m) (wFloor m (min t 8))
  obtain ⟨a1,price,first,second,lo,gap,mon⟩ := a
  obtain ⟨c0,x⟩ := s.tier (by omega) ht first
  obtain ⟨j0,y⟩ := s.tier (by omega) ht second
  have a0 : 1 ≤ (v.factor:ℝ) := by exact_mod_cast a1
  have cost : 1-lowerFail (m+1) (t+1) ≤ (v.factor:ℝ)*upWeight m t := by
    have r := (Rat.cast_le (K := ℝ)).mpr price
    push_cast at r
    exact (sub_le_sub_left s.el 1).trans (r.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left s.bh 1)
      (zero_le_one.trans a0)))
  have pq : (v.factor:ℝ)*piFloor m ≤ (q:ℝ) := by exact_mod_cast (le_max_left _ _ : v.factor*piFloor m ≤ q)
  have lq : (wFloor m t:ℝ) ≤ (q:ℝ) := by
    have w : wFloor m t = wFloor m (min t 8) := by
      unfold wFloor
      simp only [show min t 8 < 4 ↔ t < 4 by omega]
    rw [w]
    exact_mod_cast (le_max_right _ _ : wFloor m (min t 8) ≤ q)
  refine p.small_sign o ls hit ?_ a0 cost c0 x j0 y s.bl pq lq
  rw [Signs,← amp_cast _ hm,drift,damp_eq hm]
  have l := (Rat.cast_lt (K := ℝ)).mpr lo
  have g := (Rat.cast_lt (K := ℝ)).mpr gap
  have k := (Rat.cast_le (K := ℝ)).mpr mon
  unfold q
  push_cast [Rat.cast_max] at l g k ⊢
  exact ⟨l,g,k⟩

end Erdos1020.Slice.Traces
end
end FileTraceWindow

/- Erdos1020General/TriPrices.lean -/
section FileTriPrices
/-! Exterior prices when there are two marks. The two coefficients
have a common factor, so they can be estimated before rounding. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n t : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def factor2 (t : ℕ) := max 1 (2*(1-lowerFail 3 (t+1)))
def price2 (t : ℕ) := (2+1/(t:ℝ))/(4*lowerFail 3 (t+1))
def price1 (t : ℕ) := 2*lowerFail 2 t*price2 t

theorem fail_two (ht : 2 ≤ t) : lowerFail 2 t = (t:ℝ)/(2*t-1) := by
  apply inv_injective
  rw [← one_div,inv_lower (by decide : 1 ≤ 1) ht]
  norm_num [factor]

theorem fail_three (ht : 2 ≤ t) :
    lowerFail 3 (t+1) = ((2*(t:ℝ)+1)*(2*t+2))/((3*t+1)*(3*t+2)) := by
  apply inv_injective
  rw [← one_div,inv_lower (by decide : 1 ≤ 2) (by omega : 2 ≤ t+1)]
  norm_num [factor,prod_range_succ]
  ring_nf

theorem price2_pos (ht : 2 ≤ t) : 0 < price2 t := by
  have := lower_pos (by decide : 2 ≤ 3) (by omega : 2 ≤ t+1)
  unfold price2
  positivity

theorem fee_endpoint (ht : 2 ≤ t) :
    1/2 ≤ lowerFail 2 t ∧ lowerFail 2 t ^ 2 ≤ 1/2 ∧ lowerFail 3 (t+1) ≤ 15/28 := by
  have q : lowerFail 2 2 ≤ 2/3 := by rw [fail_two le_rfl]; norm_num
  have g : lowerFail 3 (2+1) ≤ 15/28 := by rw [fail_three le_rfl]; norm_num
  exact ⟨(Weights.two_eq ht).symm.le.trans (weight_lower le_rfl ht),
    (pow_le_pow_left₀ (lower_pos le_rfl ht).le
      ((lower_mono le_rfl le_rfl ht).trans q) 2).trans (by norm_num),
    (lower_mono (by decide) (by decide : 2 ≤ 2+1) (by omega)).trans g⟩

theorem price_top (ht : 2 ≤ t) :
    1/2 ≤ price2 t*((1-lowerFail 3 (t+1))*(1+1/(t:ℝ))) := by
  have e : price2 t*((1-lowerFail 3 (t+1))*(1+1/(t:ℝ))) =
      (5*(t:ℝ)+3)/(8*t) := by
    rw [price2,fail_three ht]
    field_simp
    ring
  rw [e]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) t]

theorem price_bottom (ht : 2 ≤ t) :
    1/2*(2+1/(t:ℝ)) = price2 t*(2*lowerFail 3 (t+1)) := by
  have := lower_pos (by decide : 2 ≤ 3) (by omega : 2 ≤ t+1)
  unfold price2
  field_simp
  norm_num

theorem tiers (ht : 2 ≤ t) : Tier 2 t 1 (price1 t) ∧ Tier 2 t 2 (price2 t) := by
  have b := Weights.two_eq ht
  have g : failure 2 t ≤ 1/2 := (failure_le_weight le_rfl ht).trans_eq b
  have q := (pow_le_pow_left₀ (failure_pos le_rfl ht).le g 2).trans (by norm_num : (1/2:ℝ)^2 ≤ 1/2)
  obtain ⟨z,s,_⟩ := fee_endpoint ht
  have h : price2 t ≤ price1 t := le_mul_of_one_le_left (price2_pos ht).le (by linarith only [z])
  have e : 0 ≤ (1-lowerFail 3 (t+1))*(1+1/(t:ℝ)) :=
    mul_nonneg (sub_nonneg.mpr (lower_lt (by decide) (by omega)).le) (by positivity)
  simp only [Tier,upWeight,b,Nat.cast_ofNat,pow_one,max_eq_right g,max_eq_right q,
    max_eq_right s,max_eq_left z]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · linarith only [price_top ht,mul_le_mul_of_nonneg_right h e]
  · unfold price1
    linarith only [congrArg (2*lowerFail 2 t * ·) (price_bottom ht)]
  · linarith only [price_top ht]
  linarith only [price_bottom ht]

theorem prices_large (ht : 3 ≤ t) :
    price1 t * factor2 t ≤ 11/8 ∧ price2 t * factor2 t ≤ 5/4 := by
  have s : 2 ≤ t := by omega
  have p := price2_pos s
  have b : 0 ≤ price1 t :=
    mul_nonneg (mul_nonneg (by norm_num) (lower_pos le_rfl s).le) p.le
  rw [factor2,mul_max_of_nonneg _ _ b,mul_max_of_nonneg _ _ p.le]
  simp only [max_le_iff,price1,price2,fail_two s,fail_three s]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  push_cast
  rw [show 2*((3:ℝ)+j)-1=5+2*j by ring]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> field_simp <;>
    apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem prices_small : price1 2 * factor2 2 ≤ 14/9 ∧ price2 2 * factor2 2 ≤ 7/6 := by
  norm_num [price1,price2,factor2,fail_two le_rfl,fail_three le_rfl,max_def]

end Erdos1020.Slice.Traces
end
end FileTriPrices

/- Erdos1020General/TriSwing.lean -/
section FileTriSwing
/-! Apply the available covariance inequality twice. After the first
pass we use the improved factor (1-l) for the variance. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
open TwoLayer
variable {n t : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
  {l q p x y c j : ℝ}

theorem swing_cut (s : Swing 2 (1/2) p x y) (p0 : 0 < p) (c0 : 0 ≤ c)
    (first : x ≤ c*p) (second : y ≤ j*p) (lt : l < 1) (le : l ≤ p)
    (sign : Signs 1 (37/16) ((1-l)*(13/16)^2) c j q) : q < p := by
  by_contra! h
  have h0 : 0 ≤ (1-l)*(13/16)^2 := mul_nonneg (sub_nonneg.mpr lt.le) (sq_nonneg _)
  have e := positive_cost sign h0 (by norm_num) p0 c0 h first (le_refl _)
  have a : drift 2 = 37/16 := by norm_num [drift,damp]
  have z : ((2 : ℕ):ℝ)*(1/2) = 1 := by norm_num
  have b := s l lt le (by rw [a,z]; exact e.1)
  rw [a,z,show allowance 2 = 13/16 by rfl] at b
  exact e.2.not_ge (b.trans (mul_le_mul_of_nonneg_left (sub_le_sub second le_rfl) h0))

theorem swing_pair (s : Swing 2 (1/2) p x y) (p0 : 0 < p)
    (alt : x ≤ 14/9*p ∧ y ≤ 7/6*p ∨ x ≤ 11/8*p ∧ y ≤ 5/4*p) :
    1/25 < p := by
  rcases alt with ⟨a,b⟩|⟨a,b⟩
  · exact swing_cut s p0 (by norm_num) a b zero_lt_one p0.le (by norm_num [Signs])
  have u : 3/100 < p :=
    swing_cut s p0 (by norm_num) a b zero_lt_one p0.le (by norm_num [Signs])
  exact swing_cut s p0 (by norm_num) a b (by norm_num) u.le (by norm_num [Signs])

theorem Frame.pair_prices (f : Frame 2 (t+1) M T) (o : OnLine 3 (t+1) G H) :
    budget 2 t 1 M T G H ≤ price1 t * factor2 t * density 2 t T G H ∧
    budget 2 t 2 M T G H ≤ price2 t * factor2 t * density 2 t T G H := by
  have ht : 2 ≤ t := by have := f.hr; omega
  have a : 1 ≤ factor2 t := le_max_left _ _
  have cost : 1-lowerFail 3 (t+1) ≤ factor2 t * upWeight 2 t := by
    rw [upWeight,Weights.two_eq ht]
    linarith only [show 2*(1-lowerFail 3 (t+1)) ≤ factor2 t from le_max_right _ _]
  have w := f.to_density o.toPair a cost
  have j := (price2_pos ht).le
  have c := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (lower_pos le_rfl ht).le) j
  rw [mul_assoc,mul_assoc]
  exact ⟨(f.budget_bound o (.inl rfl) c (tiers ht).1).trans
    (mul_le_mul_of_nonneg_left w c),(f.budget_bound o (.inr rfl) j (tiers ht).2).trans
    (mul_le_mul_of_nonneg_left w j)⟩

theorem Frame.pair_gap (f : Frame 2 (t+1) M T) (o : OnLine 3 (t+1) G H)
    (hit : ∃ X ∈ G, X ⊆ T) :
    1/25 < density 2 t T G H ∧ 1/30 < mass 2 (t+1) G H T := by
  have ht : 2 ≤ t := by have := f.hr; omega
  have p := f.density_pos o.toPair hit
  have s := f.swing o.toPair (LS3Hall.ls_two _ (by omega)) hit
  rw [Weights.two_eq ht] at s
  obtain ⟨x,y⟩ := f.pair_prices o
  have low : 1/25 < density 2 t T G H := by
    refine swing_pair s p ?_
    rcases ht.eq_or_lt with rfl|u
    · exact .inl ⟨x.trans (mul_le_mul_of_nonneg_right prices_small.1 p.le),
        y.trans (mul_le_mul_of_nonneg_right prices_small.2 p.le)⟩
    exact .inr ⟨x.trans (mul_le_mul_of_nonneg_right (prices_large u).1 p.le),
      y.trans (mul_le_mul_of_nonneg_right (prices_large u).2 p.le)⟩
  refine ⟨low,?_⟩
  have a := f.room
  have e := (fee_endpoint ht).2.2
  have u := f.lower_mean o.toPair
  rw [Nat.add_sub_cancel] at u
  have v := (avg_range (S := layer t T) fun X _ => o.range X).1
  rw [density,Score,upWeight,Weights.two_eq ht] at low
  rw [gain_mean (by omega),Nat.add_sub_cancel]
  linarith only [low,v,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr u)]

end Erdos1020.Slice.Traces
end
end FileTriSwing

/- Erdos1020General/TriAtlas.lean -/
section FileTriAtlas
/-! The three-row analogue of the seven covers.
Generated from triples.txt by notes/chord/exact/tri_domains.py. -/

namespace Erdos1020.Domains

def tri : Region → List Segment
  | .low => [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨1,26⟩,⟨1,26⟩,26⟩, ⟨⟨1,27⟩,⟨1,27⟩,27⟩,
      ⟨⟨1,28⟩,⟨1,28⟩,28⟩, ⟨⟨1,29⟩,⟨1,29⟩,29⟩, ⟨⟨1,30⟩,⟨1,30⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩,
      ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨1,35⟩,⟨1,35⟩,35⟩,
      ⟨⟨1,36⟩,⟨1,36⟩,36⟩, ⟨⟨67,2816⟩,⟨7,256⟩,42⟩, ⟨⟨1,43⟩,⟨1,43⟩,43⟩, ⟨⟨1,44⟩,⟨1,44⟩,44⟩,
      ⟨⟨59,2752⟩,⟨187,8256⟩,46⟩, ⟨⟨1,47⟩,⟨1,47⟩,47⟩, ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,49⟩,⟨1,49⟩,49⟩,
      ⟨⟨19,952⟩,⟨401,19992⟩,50⟩, ⟨⟨1,51⟩,⟨1,51⟩,51⟩, ⟨⟨829,43120⟩,⟨167,8624⟩,52⟩, ⟨⟨1,53⟩,⟨1,53⟩,53⟩,
      ⟨⟨43,2332⟩,⟨217,11660⟩,54⟩, ⟨⟨1,55⟩,⟨1,55⟩,55⟩, ⟨⟨1,56⟩,⟨1,56⟩,56⟩, ⟨⟨1,57⟩,⟨1,57⟩,57⟩,
      ⟨⟨1,58⟩,⟨1,58⟩,58⟩, ⟨⟨1,59⟩,⟨1,59⟩,59⟩, ⟨⟨1927,116480⟩,⟨389,23296⟩,60⟩, ⟨⟨1,61⟩,⟨1,61⟩,61⟩,
      ⟨⟨1,62⟩,⟨1,62⟩,62⟩, ⟨⟨501,31720⟩,⟨39,2440⟩,63⟩, ⟨⟨1,64⟩,⟨1,64⟩,64⟩, ⟨⟨1,65⟩,⟨1,65⟩,65⟩,
      ⟨⟨1,66⟩,⟨1,66⟩,66⟩, ⟨⟨89,5984⟩,⟨269,17952⟩,67⟩, ⟨⟨1,68⟩,⟨1,68⟩,68⟩, ⟨⟨1,69⟩,⟨1,69⟩,69⟩,
      ⟨⟨93,6532⟩,⟨281,19596⟩,70⟩, ⟨⟨1,71⟩,⟨1,71⟩,71⟩, ⟨⟨1,72⟩,⟨1,72⟩,72⟩, ⟨⟨97,7104⟩,⟨293,21312⟩,73⟩,
      ⟨⟨1,74⟩,⟨1,74⟩,74⟩, ⟨⟨133,9984⟩,⟨401,29952⟩,75⟩, ⟨⟨1,76⟩,⟨1,76⟩,76⟩, ⟨⟨613,47424⟩,⟨619,47424⟩,77⟩,
      ⟨⟨1,78⟩,⟨1,78⟩,78⟩, ⟨⟨1,79⟩,⟨1,79⟩,79⟩, ⟨⟨1,80⟩,⟨1,80⟩,80⟩, ⟨⟨1,81⟩,⟨1,81⟩,81⟩,
      ⟨⟨1,82⟩,⟨1,82⟩,82⟩, ⟨⟨331,27492⟩,⟨111,9164⟩,83⟩, ⟨⟨1,84⟩,⟨1,84⟩,84⟩, ⟨⟨1,85⟩,⟨1,85⟩,85⟩,
      ⟨⟨1,86⟩,⟨1,86⟩,86⟩, ⟨⟨1,87⟩,⟨1,87⟩,87⟩, ⟨⟨1,88⟩,⟨1,88⟩,88⟩, ⟨⟨1,89⟩,⟨1,89⟩,89⟩,
      ⟨⟨359,32384⟩,⟨361,32384⟩,90⟩, ⟨⟨1,91⟩,⟨1,91⟩,91⟩, ⟨⟨1,92⟩,⟨1,92⟩,92⟩, ⟨⟨1,93⟩,⟨1,93⟩,93⟩,
      ⟨⟨1,94⟩,⟨1,94⟩,94⟩, ⟨⟨3041,291648⟩,⟨3071,291648⟩,95⟩, ⟨⟨1,96⟩,⟨1,96⟩,96⟩, ⟨⟨257,25088⟩,⟨781,75264⟩,97⟩,
      ⟨⟨1,98⟩,⟨1,98⟩,98⟩, ⟨⟨1,99⟩,⟨1,99⟩,99⟩, ⟨⟨133,13332⟩,⟨401,39996⟩,100⟩, ⟨⟨1,101⟩,⟨1,101⟩,101⟩,
      ⟨⟨271,27720⟩,⟨13,1320⟩,102⟩, ⟨⟨1,103⟩,⟨1,103⟩,103⟩, ⟨⟨829,86520⟩,⟨167,17304⟩,104⟩, ⟨⟨1,105⟩,⟨1,105⟩,105⟩,
      ⟨⟨1,106⟩,⟨1,106⟩,106⟩, ⟨⟨71,7632⟩,⟨215,22896⟩,107⟩, ⟨⟨1,108⟩,⟨1,108⟩,108⟩, ⟨⟨1745,191648⟩,⟨1759,191648⟩,109⟩,
      ⟨⟨1,110⟩,⟨1,110⟩,110⟩, ⟨⟨1,111⟩,⟨1,111⟩,111⟩, ⟨⟨1,112⟩,⟨1,112⟩,112⟩, ⟨⟨1,113⟩,⟨1,113⟩,113⟩,
      ⟨⟨1,114⟩,⟨1,114⟩,114⟩, ⟨⟨1,115⟩,⟨1,115⟩,115⟩, ⟨⟨1,116⟩,⟨1,116⟩,116⟩, ⟨⟨1,117⟩,⟨1,117⟩,117⟩,
      ⟨⟨235,27816⟩,⟨79,9272⟩,118⟩, ⟨⟨1,119⟩,⟨1,119⟩,119⟩, ⟨⟨479,58072⟩,⟨485,58072⟩,121⟩, ⟨⟨1,122⟩,⟨1,122⟩,122⟩,
      ⟨⟨1,123⟩,⟨1,123⟩,123⟩, ⟨⟨1,124⟩,⟨1,124⟩,124⟩, ⟨⟨1,125⟩,⟨1,125⟩,125⟩, ⟨⟨1,126⟩,⟨1,126⟩,126⟩,
      ⟨⟨1351,173184⟩,⟨1369,173184⟩,128⟩, ⟨⟨1,129⟩,⟨1,129⟩,129⟩, ⟨⟨21,2752⟩,⟨233,30272⟩,131⟩, ⟨⟨1,132⟩,⟨1,132⟩,132⟩,
      ⟨⟨1,133⟩,⟨1,133⟩,133⟩, ⟨⟨1,134⟩,⟨1,134⟩,134⟩, ⟨⟨537,72884⟩,⟨543,72884⟩,135⟩, ⟨⟨1,136⟩,⟨1,136⟩,136⟩,
      ⟨⟨1,137⟩,⟨1,137⟩,137⟩, ⟨⟨4421,612864⟩,⟨1481,204288⟩,138⟩, ⟨⟨1,139⟩,⟨1,139⟩,139⟩, ⟨⟨1,140⟩,⟨1,140⟩,140⟩,
      ⟨⟨2249,320256⟩,⟨2279,320256⟩,142⟩, ⟨⟨1,143⟩,⟨1,143⟩,143⟩, ⟨⟨1,144⟩,⟨1,144⟩,144⟩, ⟨⟨1,145⟩,⟨1,145⟩,145⟩,
      ⟨⟨1,146⟩,⟨1,146⟩,146⟩, ⟨⟨941,139200⟩,⟨947,139200⟩,147⟩, ⟨⟨1,148⟩,⟨1,148⟩,148⟩, ⟨⟨1187,177600⟩,⟨399,59200⟩,149⟩,
      ⟨⟨1,150⟩,⟨1,150⟩,150⟩, ⟨⟨2411,368880⟩,⟨2453,368880⟩,152⟩, ⟨⟨1,153⟩,⟨1,153⟩,153⟩, ⟨⟨613,94860⟩,⟨619,94860⟩,154⟩,
      ⟨⟨1,155⟩,⟨1,155⟩,155⟩, ⟨⟨23,3604⟩,⟨209,32436⟩,156⟩, ⟨⟨1,159⟩,⟨1,157⟩,159⟩, ⟨⟨1,160⟩,⟨1,160⟩,160⟩,
      ⟨⟨1,161⟩,⟨1,161⟩,161⟩, ⟨⟨259,42240⟩,⟨87,14080⟩,163⟩, ⟨⟨1,164⟩,⟨1,164⟩,164⟩, ⟨⟨1,165⟩,⟨1,165⟩,165⟩,
      ⟨⟨53,8960⟩,⟨271,44800⟩,169⟩, ⟨⟨1,170⟩,⟨1,170⟩,170⟩, ⟨⟨1,171⟩,⟨1,171⟩,171⟩, ⟨⟨549,95200⟩,⟨111,19040⟩,173⟩,
      ⟨⟨1,174⟩,⟨1,174⟩,174⟩, ⟨⟨1,175⟩,⟨1,175⟩,175⟩, ⟨⟨569,101376⟩,⟨961,168960⟩,178⟩, ⟨⟨1,181⟩,⟨1,179⟩,181⟩,
      ⟨⟨33,6086⟩,⟨369,66946⟩,184⟩, ⟨⟨1,187⟩,⟨1,185⟩,187⟩, ⟨⟨6013,1134144⟩,⟨2017,378048⟩,188⟩, ⟨⟨1,189⟩,⟨1,189⟩,189⟩,
      ⟨⟨1013,193536⟩,⟨1019,193536⟩,191⟩, ⟨⟨1,192⟩,⟨1,192⟩,192⟩, ⟨⟨685,133056⟩,⟨691,133056⟩,194⟩, ⟨⟨1,195⟩,⟨1,195⟩,195⟩,
      ⟨⟨29,5720⟩,⟨263,51480⟩,197⟩, ⟨⟨1,198⟩,⟨1,198⟩,198⟩, ⟨⟨1,199⟩,⟨1,199⟩,199⟩, ⟨⟨3187,643168⟩,⟨3229,643168⟩,201⟩,
      ⟨⟨1,202⟩,⟨1,202⟩,202⟩, ⟨⟨325,66864⟩,⟨549,111440⟩,205⟩, ⟨⟨1,206⟩,⟨1,206⟩,206⟩, ⟨⟨1,207⟩,⟨1,207⟩,207⟩,
      ⟨⟨829,173040⟩,⟨167,34608⟩,208⟩, ⟨⟨1,209⟩,⟨1,209⟩,209⟩, ⟨⟨1,210⟩,⟨1,210⟩,210⟩, ⟨⟨3379,716400⟩,⟨227,47760⟩,212⟩,
      ⟨⟨1,213⟩,⟨1,213⟩,213⟩, ⟨⟨61,13206⟩,⟨433,92442⟩,216⟩, ⟨⟨1,217⟩,⟨1,217⟩,217⟩, ⟨⟨29,6390⟩,⟨49,10650⟩,220⟩,
      ⟨⟨1,225⟩,⟨1,221⟩,225⟩, ⟨⟨1,226⟩,⟨1,226⟩,226⟩, ⟨⟨3631,835296⟩,⟨1227,278432⟩,230⟩, ⟨⟨1,231⟩,⟨1,231⟩,231⟩,
      ⟨⟨619,144640⟩,⟨1871,433920⟩,233⟩, ⟨⟨1,234⟩,⟨1,234⟩,234⟩, ⟨⟨1,235⟩,⟨1,235⟩,235⟩, ⟨⟨157,37440⟩,⟨53,12480⟩,238⟩,
      ⟨⟨1,239⟩,⟨1,239⟩,239⟩, ⟨⟨1,240⟩,⟨1,240⟩,240⟩, ⟨⟨7727,1873088⟩,⟨7793,1873088⟩,242⟩, ⟨⟨1,243⟩,⟨1,243⟩,243⟩,
      ⟨⟨1,244⟩,⟨1,244⟩,244⟩, ⟨⟨653,161352⟩,⟨659,161352⟩,247⟩, ⟨⟨1,248⟩,⟨1,248⟩,248⟩, ⟨⟨1,249⟩,⟨1,249⟩,249⟩,
      ⟨⟨499,125874⟩,⟨505,125874⟩,252⟩, ⟨⟨1,253⟩,⟨1,253⟩,253⟩, ⟨⟨1,254⟩,⟨1,254⟩,254⟩, ⟨⟨2039,524216⟩,⟨187,47656⟩,257⟩,
      ⟨⟨1,258⟩,⟨1,258⟩,258⟩, ⟨⟨1,259⟩,⟨1,259⟩,259⟩, ⟨⟨47,12736⟩,⟨49,12736⟩,270⟩, ⟨⟨1,273⟩,⟨1,271⟩,273⟩,
      ⟨⟨274,75609⟩,⟨92,25203⟩,275⟩, ⟨⟨1,279⟩,⟨1,276⟩,279⟩, ⟨⟨4483,1266112⟩,⟨4525,1266112⟩,282⟩, ⟨⟨1,286⟩,⟨1,283⟩,286⟩,
      ⟨⟨2291,661088⟩,⟨2309,661088⟩,288⟩, ⟨⟨1,292⟩,⟨1,289⟩,292⟩, ⟨⟨9437,2792384⟩,⟨9539,2792384⟩,295⟩, ⟨⟨1,296⟩,⟨1,296⟩,296⟩,
      ⟨⟨4739,1416064⟩,⟨4781,1416064⟩,298⟩, ⟨⟨1,299⟩,⟨1,299⟩,299⟩, ⟨⟨1199,362304⟩,⟨403,120768⟩,302⟩, ⟨⟨1,306⟩,⟨1,303⟩,306⟩,
      ⟨⟨2459,762496⟩,⟨355,108928⟩,310⟩, ⟨⟨1,314⟩,⟨1,311⟩,314⟩, ⟨⟨5031,1602272⟩,⟨5097,1602272⟩,318⟩, ⟨⟨1,322⟩,⟨1,319⟩,322⟩,
      ⟨⟨1,326⟩,⟨1,323⟩,326⟩, ⟨⟨1307,432820⟩,⟨265,86564⟩,331⟩, ⟨⟨1,335⟩,⟨1,332⟩,335⟩, ⟨⟨1795,609824⟩,⟨5447,1829472⟩,339⟩,
      ⟨⟨1,340⟩,⟨1,340⟩,340⟩, ⟨⟨1,341⟩,⟨1,341⟩,341⟩, ⟨⟨547,187680⟩,⟨183,62560⟩,343⟩, ⟨⟨1,344⟩,⟨1,344⟩,344⟩,
      ⟨⟨1,345⟩,⟨1,345⟩,345⟩, ⟨⟨1381,481440⟩,⟨93,32096⟩,348⟩, ⟨⟨1,351⟩,⟨1,349⟩,351⟩, ⟨⟨1,354⟩,⟨1,352⟩,354⟩,
      ⟨⟨11461,4113728⟩,⟨683,241984⟩,358⟩, ⟨⟨1,359⟩,⟨1,359⟩,359⟩, ⟨⟨443,160832⟩,⟨5809,2090816⟩,363⟩, ⟨⟨1,364⟩,⟨1,364⟩,364⟩,
      ⟨⟨73,26925⟩,⟨123,44875⟩,368⟩, ⟨⟨1,369⟩,⟨1,369⟩,369⟩, ⟨⟨197,73800⟩,⟨111,41000⟩,374⟩, ⟨⟨1,375⟩,⟨1,375⟩,375⟩,
      ⟨⟨6017,2286112⟩,⟨6095,2286112⟩,379⟩, ⟨⟨1,387⟩,⟨1,380⟩,387⟩, ⟨⟨6197,2419840⟩,⟨329,127360⟩,390⟩, ⟨⟨1,398⟩,⟨1,391⟩,398⟩,
      ⟨⟨1,751⟩,⟨1,399⟩,751⟩, ⟨⟨5,4256⟩,⟨17,12768⟩,851⟩, ⟨⟨1,1704⟩,⟨1,852⟩,1704⟩, ⟨⟨0,1⟩,⟨1,1705⟩,0⟩]
  | .high => [⟨⟨1,29⟩,⟨1,24⟩,29⟩, ⟨⟨11,384⟩,⟨13,384⟩,34⟩, ⟨⟨1,48⟩,⟨1,35⟩,48⟩, ⟨⟨1,82⟩,⟨1,49⟩,82⟩,
      ⟨⟨13,1568⟩,⟨19,1568⟩,120⟩, ⟨⟨1,148⟩,⟨1,121⟩,148⟩, ⟨⟨3,1936⟩,⟨13,1936⟩,645⟩, ⟨⟨0,1⟩,⟨1,646⟩,0⟩]
  | .middle => [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨197,4992⟩,⟨203,4992⟩,25⟩, ⟨⟨1,26⟩,⟨1,26⟩,26⟩, ⟨⟨55,1536⟩,⟨19,512⟩,27⟩,
      ⟨⟨1,28⟩,⟨1,28⟩,28⟩, ⟨⟨1,29⟩,⟨1,29⟩,29⟩, ⟨⟨59,1792⟩,⟨61,1792⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩,
      ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨93,3344⟩,⟨289,10032⟩,35⟩,
      ⟨⟨1,36⟩,⟨1,36⟩,36⟩, ⟨⟨293,10944⟩,⟨299,10944⟩,37⟩, ⟨⟨1,38⟩,⟨1,38⟩,38⟩, ⟨⟨211,8448⟩,⟨221,8448⟩,40⟩,
      ⟨⟨1,41⟩,⟨1,41⟩,41⟩, ⟨⟨83,3526⟩,⟨85,3526⟩,42⟩, ⟨⟨1,43⟩,⟨1,43⟩,43⟩, ⟨⟨349,15744⟩,⟨121,5248⟩,45⟩,
      ⟨⟨1,46⟩,⟨1,46⟩,46⟩, ⟨⟨371,17664⟩,⟨127,5888⟩,47⟩, ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,58⟩,⟨1,49⟩,58⟩,
      ⟨⟨253,17052⟩,⟨97,5684⟩,67⟩, ⟨⟨1,72⟩,⟨1,68⟩,72⟩, ⟨⟨1183,94656⟩,⟨1297,94656⟩,80⟩, ⟨⟨1,81⟩,⟨1,81⟩,81⟩,
      ⟨⟨1,82⟩,⟨1,82⟩,82⟩, ⟨⟨55,4698⟩,⟨19,1566⟩,85⟩, ⟨⟨1,86⟩,⟨1,86⟩,86⟩, ⟨⟨1,87⟩,⟨1,87⟩,87⟩,
      ⟨⟨1,112⟩,⟨9,784⟩,112⟩, ⟨⟨1,119⟩,⟨1,113⟩,119⟩, ⟨⟨981,171760⟩,⟨1443,171760⟩,175⟩, ⟨⟨1,190⟩,⟨1,176⟩,190⟩,
      ⟨⟨13,3616⟩,⟨19,3616⟩,278⟩, ⟨⟨1,287⟩,⟨1,279⟩,287⟩, ⟨⟨83,29574⟩,⟨719,207018⟩,356⟩, ⟨⟨1,371⟩,⟨1,357⟩,371⟩,
      ⟨⟨1,1116⟩,⟨1,372⟩,1116⟩, ⟨⟨0,1⟩,⟨1,1117⟩,0⟩]
  | .far => [⟨⟨1,24⟩,⟨1,24⟩,24⟩, ⟨⟨1,25⟩,⟨1,25⟩,25⟩, ⟨⟨1,26⟩,⟨1,26⟩,26⟩, ⟨⟨1,27⟩,⟨1,27⟩,27⟩,
      ⟨⟨1,28⟩,⟨1,28⟩,28⟩, ⟨⟨1,29⟩,⟨1,29⟩,29⟩, ⟨⟨237,7168⟩,⟨243,7168⟩,30⟩, ⟨⟨1,31⟩,⟨1,31⟩,31⟩,
      ⟨⟨1,32⟩,⟨1,32⟩,32⟩, ⟨⟨1,33⟩,⟨1,33⟩,33⟩, ⟨⟨1,34⟩,⟨1,34⟩,34⟩, ⟨⟨23,814⟩,⟨71,2442⟩,35⟩,
      ⟨⟨1,36⟩,⟨1,36⟩,36⟩, ⟨⟨1,37⟩,⟨1,37⟩,37⟩, ⟨⟨139,5632⟩,⟨149,5632⟩,40⟩, ⟨⟨1,41⟩,⟨1,41⟩,41⟩,
      ⟨⟨165,7052⟩,⟨171,7052⟩,42⟩, ⟨⟨1,43⟩,⟨1,43⟩,43⟩, ⟨⟨1403,62976⟩,⟨1445,62976⟩,44⟩, ⟨⟨1,45⟩,⟨1,45⟩,45⟩,
      ⟨⟨49,2304⟩,⟨251,11520⟩,47⟩, ⟨⟨1,48⟩,⟨1,48⟩,48⟩, ⟨⟨1,49⟩,⟨1,49⟩,49⟩, ⟨⟨33,1666⟩,⟨101,4998⟩,50⟩,
      ⟨⟨1,51⟩,⟨1,51⟩,51⟩, ⟨⟨839,47040⟩,⟨181,9408⟩,56⟩, ⟨⟨1,60⟩,⟨1,57⟩,60⟩, ⟨⟨2127,144256⟩,⟨2385,144256⟩,67⟩,
      ⟨⟨1,70⟩,⟨1,68⟩,70⟩, ⟨⟨71,5168⟩,⟨73,5168⟩,72⟩, ⟨⟨1,76⟩,⟨1,73⟩,76⟩, ⟨⟨311,25024⟩,⟨329,25024⟩,80⟩,
      ⟨⟨1,83⟩,⟨1,81⟩,83⟩, ⟨⟨335,29808⟩,⟨119,9936⟩,88⟩, ⟨⟨1,92⟩,⟨1,89⟩,92⟩, ⟨⟨15,1568⟩,⟨17,1568⟩,104⟩,
      ⟨⟨1,112⟩,⟨1,105⟩,112⟩, ⟨⟨181,21000⟩,⟨187,21000⟩,116⟩, ⟨⟨1,125⟩,⟨1,117⟩,125⟩, ⟨⟨361,52080⟩,⟨83,10416⟩,144⟩,
      ⟨⟨1,158⟩,⟨1,145⟩,158⟩, ⟨⟨1283,215760⟩,⟨91,14384⟩,168⟩, ⟨⟨1,186⟩,⟨1,169⟩,186⟩, ⟨⟨1,240⟩,⟨3,560⟩,240⟩,
      ⟨⟨1,275⟩,⟨1,241⟩,275⟩, ⟨⟨1169,390420⟩,⟨283,78084⟩,333⟩, ⟨⟨1,405⟩,⟨1,334⟩,405⟩, ⟨⟨13,7712⟩,⟨19,7712⟩,593⟩,
      ⟨⟨1,950⟩,⟨1,594⟩,950⟩, ⟨⟨1,1584⟩,⟨5,4752⟩,1584⟩, ⟨⟨0,1⟩,⟨1,1585⟩,0⟩]
  | .small => [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨1,87⟩,⟨1,49⟩,87⟩, ⟨⟨1,112⟩,⟨9,784⟩,112⟩, ⟨⟨1,190⟩,⟨1,113⟩,190⟩,
      ⟨⟨13,3616⟩,⟨19,3616⟩,278⟩, ⟨⟨1,343⟩,⟨1,279⟩,343⟩, ⟨⟨1,1488⟩,⟨13,4464⟩,1488⟩, ⟨⟨0,1⟩,⟨1,1489⟩,0⟩]
  | .medium => [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨0,1⟩,⟨1,49⟩,0⟩]
  | .large => [⟨⟨1,48⟩,⟨1,24⟩,48⟩, ⟨⟨0,1⟩,⟨1,49⟩,0⟩]

set_option maxHeartbeats 800000 in
theorem tri_valid (z : Region) : valid 24 (tri z) = true := by
  cases z <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem tri_size : 7 * 21 +
    (tri .low).length +
    (tri .high).length +
    (tri .middle).length +
    (tri .far).length +
    (tri .small).length +
    (tri .medium).length +
    (tri .large).length = 488 := by decide +kernel

structure ThreeClaims (P : ℕ → Prop) (s : List Segment) : Prop where
  grid : ∀ r : ℕ, 3 ≤ r → r < 24 → P r
  line : ∀ t ∈ s, ∀ r : ℕ, t.holds r → P r

theorem tri_complete {P : Region → ℕ → Prop}
    (inputs : ∀ z, ThreeClaims (P z) (tri z)) (z : Region) (r : ℕ) (hr : 3 ≤ r) : P z r := by
  rcases Nat.lt_or_ge r 24 with h|h
  · exact (inputs z).grid r hr h
  obtain ⟨t,mem,contains⟩ := reaches (tri_valid z) h
  exact (inputs z).line t mem r contains

end Erdos1020.Domains
end FileTriAtlas

/- Erdos1020General/OppositeMean.lean -/
section FileOppositeMean
/-! The three-row product inequality in terms of the blend T, its
disjoint average and the discrepancy V. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r : ℕ} {G : Family n} {H f : Row n → ℝ}

theorem polar (r : ℕ) (u w : Row n → ℝ) :
    let T := fun X => (1/2:ℝ)*u X + (1/2:ℝ)*w X
    let V := fun X => u X - w X
    ip r (K r univ T) T - ip r (K r univ V) V / 4 = ip r u (K r univ w) := by
  let e := dotK (univ : Row n) r r u w
  dsimp only [ip,space]
  rw [comm _ u (K r univ w)]
  have t : K r univ (fun X => (1/2:ℝ)*u X + (1/2:ℝ)*w X) =
      fun X => (1/2:ℝ)*K r univ u X + (1/2:ℝ)*K r univ w X := by
    ext X
    simp only [K,avg_add,avg_mul_left]
  have v : K r univ (fun X => u X-w X) =
      fun X => K r univ u X - K r univ w X := by
    ext X
    exact avg_sub _ _ _
  rw [t,v,EMC.Spec.add,EMC.Spec.sub,EMC.Spec.scale,EMC.Spec.scale]
  simp only [comm _ (K r univ u) (fun X => (1/2:ℝ)*u X + (1/2:ℝ)*w X),
    comm _ (K r univ w) (fun X => (1/2:ℝ)*u X + (1/2:ℝ)*w X),
    comm _ (K r univ u) (fun X => u X-w X),comm _ (K r univ w) (fun X => u X-w X),
    EMC.Spec.add,EMC.Spec.sub,EMC.Spec.scale]
  linarith only [e,comm (layer r univ) (K r univ u) w,comm (layer r univ) (K r univ w) u]

theorem budget (p : Probability r f) : ip r (K r univ f) f ≤ mean r f := by
  refine avg_mono fun X hx => ?_
  have h : K r univ f X ≤ 1 :=
    (avg_range fun Y hy => p Y (mem_powersetCard.mpr
      ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩)).2
  exact mul_le_of_le_one_left (p _ hx).1 h

theorem product_min (p : Pair 3 r G H) (hr : 2 ≤ r) (pop : n = 3*r-1) :
    let T := upperTest 2 r G H
    ip r (K r univ T) T - excess r G H / 4 ≤ mean r (offProduct r G H) := by
  have t := budget (p.gap_prob (by omega))
  rw [gap_mean (by omega : r ≤ n)] at t
  have e := polar r (ind G) (nested (r-1) H)
  dsimp only at e
  dsimp only [upperTest,blend,upWeight]
  rw [Weights.two_eq hr,show (1:ℝ)-1/2=1/2 by norm_num,mean_product hr pop]
  unfold blend
  unfold gapField at t
  linarith only [e,t]

theorem tangent (p : Probability r f) (g h : Row n → ℝ)
    (bound : ∀ X ∈ space r (Fin n), g X ≤ (1-f X)*(h X)^2) :
    mean r g ≤ ip r h h - 2*mean r f*ip r h f + mean r f^3 := by
  have e : mean r f^3 = mean r f^2 * mean r f := by ring
  rw [e]
  unfold ip dot mean
  rw [← avg_mul_left _ (2*_),← avg_mul_left _ (_^2),← avg_sub,← avg_add]
  refine avg_mono fun X hx => ?_
  linarith only [bound X hx,mul_nonneg (p _ hx).1 (sq_nonneg (h X-avg (space r (Fin n)) f))]

theorem observation (p : Pair 3 r G H) (hr : 2 ≤ r) (pop : n = 3*r-1) :
    let T := upperTest 2 r G H
    let W := K r univ T
    let m := mean r T
    (1+2*m)*ip r W T ≤ m^3 + ip r W W + excess r G H/4 := by
  have a := product_min p hr pop
  have b := tangent (p.blend_prob hr 2 le_rfl) _ _ (fun _ hx => off_bound p hr pop hx)
  dsimp only at a ⊢
  linarith only [a,b]

end Erdos1020.Slice.Ordered
end
end FileOppositeMean

/- Erdos1020General/OppositeSpectrum.lean -/
section FileOppositeSpectrum
/-! Spectral estimates when the two remaining rows have sizes r and r-1.
The degree-two disjoint eigenvalue here is rho/2. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r : ℕ} {G : Family n} {H f : Row n → ℝ}

theorem three_rates (hr : 3 ≤ r) (pop : n = 3*r-1) :
    lo r (n-r) ≤ 1/2 ∧ hi r (n-r) ≤ 1/4 ∧ rate n r ≤ 3/5 := by
  have a : lo r (n-r) ≤ 1/2 := by
    simpa [xParam] using lo_bound (k := 2) le_rfl hr pop
  refine ⟨a,?_,?_⟩
  · have b : ((r-2:ℕ):ℝ)/(n-r-2:ℕ) ≤ 1/2 := by
      have u : (0:ℝ) < (n-r-2:ℕ) := by exact_mod_cast (show 0 < n-r-2 by omega)
      rw [div_le_div_iff₀ u (by norm_num)]
      exact_mod_cast (show (r-2)*2 ≤ 1*(n-r-2) by omega)
    rw [hi]
    linarith only [mul_le_mul a b (by positivity) (by norm_num)]
  · have u : (0:ℝ) < (n-r:ℕ) := by exact_mod_cast (show 0 < n-r by omega)
    rw [rate,div_le_div_iff₀ u (by norm_num)]
    exact_mod_cast (show r*5 ≤ 3*(n-r) by omega)

theorem higher (p : Probability r f) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    ip r (D r f) f ≤ cov r f f ∧
    ip r (D r f) f ≤ linearGram r f f + cov r f f / 4 ∧
    ip r (D r f) (D r f) ≤ linearGram r f f + 1/16 := by
  obtain ⟨l,h,_⟩ := three_rates hr pop
  obtain ⟨pn,le⟩ := linear_size (by omega : 1 ≤ r) (by omega) f
  have b := projected_fin hr (by omega : 2*r ≤ n) f
  have c := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr le)
  have sq : lo r (n-r)^2 ≤ 1/4 := by nlinarith only [lo_nonneg r (n-r),l]
  have z := b.square_bound (hi_le_lo hr (show r ≤ n-r by omega))
  refine ⟨?_,?_,?_⟩
  · linarith only [b.2.1,c,le]
  · linarith only [b.2.1,c,pn]
  linarith only [z,mul_le_mul_of_nonneg_right sq (sub_nonneg.mpr le),pn,p.quarter]

theorem disjoint_square (hr : 2 ≤ r) (hn : 2*r ≤ n) (f : Row n → ℝ) :
    ip r (K r univ f) (K r univ f) =
      mean r f^2 + rate n r^2 * ip r (D r f) (D r f) := by
  have h : mean r (K r univ f) = mean r f :=
    avg_disj_marginal _ _ _ (by rw [card_univ,Fintype.card_fin]; omega) _
  have g : mean r (fun _ : Row n => mean r f^2) = mean r f^2 :=
    avg_const (powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)) _
  have h1 := rate_pos hr (by omega : r < n)
  have e : rate n r ^ 2 * ip r (D r f) (D r f) =
      mean r (fun _ : Row n => mean r f^2) - 2*mean r f*mean r (K r univ f) +
      ip r (K r univ f) (K r univ f) := by
    unfold ip dot
    change _ = avg _ _ - _ * avg _ _ + _
    rw [← avg_mul_left,← avg_mul_left _ (2*_),← avg_sub,← avg_add]
    refine avg_congr fun X _ => ?_
    have a : D r f X = (mean r f - K r univ f X) / rate n r := by
      rw [D,Fintype.card_fin,ratio_one]; rfl
    rw [a]
    field_simp
    ring
  rw [h,g] at e
  linarith only [e]

theorem joint_lower (p : Pair 3 r G H) (hr : 3 ≤ r) (pop : n = 3*r-1) :
    let T := upperTest 2 r G H
    let m := mean r T
    let b := lowWeight 3 r
    let u := b^2 * energy 2 r G H + 1/16
    m^3 ≤ excess r G H/4 + ((1+2*m)*rate n r + rate n r^2)*u := by
  have t : 2 ≤ r := by omega
  have hn : r < n := by omega
  have z := rate_pos t hn
  have u := p.blend_prob t 2 le_rfl
  have a : 0 ≤ mean r (upperTest 2 r G H) := (avg_range u).1
  obtain ⟨_,q,s⟩ := higher u hr pop
  rw [scaled_energy (k := 2) le_rfl t hn] at q s
  have l := mul_le_mul_of_nonneg_left (q.trans (add_le_add_right
    (div_le_div_of_nonneg_right u.quarter (show (0:ℝ) ≤ 4 by norm_num)) _)) z.le
  rw [D_pair t hn] at l
  have b := observation p t pop
  dsimp only at b ⊢
  rw [disjoint_square t (by omega)] at b
  linarith only [b,mul_le_mul_of_nonneg_left s (sq_nonneg (rate n r)),
    mul_le_mul_of_nonneg_left l (show 0 ≤ 1+2*mean r (upperTest 2 r G H) by positivity)]

end Erdos1020.Slice.Ordered
end
end FileOppositeSpectrum
