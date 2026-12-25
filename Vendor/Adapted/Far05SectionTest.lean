module

public import Vendor.Adapted.Far04SectionLimit

@[expose] public section

/- Adapted from Rasmus Hjulskov, v2.0.0, MIT. See Vendor/README.md.
The scalar table and inequalities are checked in the kernel. -/

/- Erdos1020General/SectionTest.lean -/
section SrcSectionTest
/-! The finite tests. Each lower quadratic has two positive endpoint values.
The sum of its two mixed entries can have either sign. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

def cut : ℝ := 12/25

def Quad (A B D : ℝ) : Prop :=
  0 < A ∧ 0 < D ∧ (0 < B ∨ B^2 < 4*A*D)

def Costs (a : Factors ℝ) (v : Advice ℝ) (e : ℝ) : Prop :=
  0 < a.lineMargin v e ∧ 0 < a.distMargin v e ∧ 0 < a.prodMargin v e

def End (a : Factors ℝ) (v : Advice ℝ) (e : ℝ) : Prop :=
  Quad (a.polar v e 0 0) (a.polar v e 0 1 + a.polar v e 1 0) (a.polar v e 1 1)

structure Test (a : Factors ℝ) (v : Advice ℝ) : Prop where
  w0 : 0 ≤ v.w
  w1 : v.w ≤ 1
  t : 0 < v.t
  dist : 0 < v.dist
  prod : 0 < v.prod
  theta : 0 < a.theta
  bound : 2*a.xi < 1
  c0 : 0 < a.C
  c1 : a.C < 1-a.b
  left : 0 < a.start
  right : a.start < cut
  beginLow : End a v a.start
  endLow : End a v 1
  beginTop : a.top v cut < 0
  endTop : a.top v 1 < 0
  beginPrice : Costs a v a.start
  endPrice : Costs a v cut

structure Basic (a : Factors ℝ) : Prop where
  x0 : 0 < a.x
  x1 : a.x < 1
  b0 : 0 < a.b
  b1 : 0 < 1-a.b
  B0 : 0 < a.B
  B1 : 0 < 1-a.B
  rho : 0 < a.rho
  c0 : 0 < a.c
  c1 : a.c < 1
  F : 0 < a.F
  xi : a.xi = a.x*a.theta
  ratio : a.rho/(1+a.rho) = a.x/a.F

theorem basic (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    Basic (actual n k r) := by
  have p := off_size hk (by omega) pop
  have t := Nat.mul_le_mul_right r hk
  have x : xParam k < 1 := (x_half hk).trans_lt (by norm_num)
  refine ⟨show 0 < 1/(k:ℝ) by positivity,x,low_pos (by omega) (by omega),
    up_pos (by omega) (by omega),low_pos hk (by omega),up_pos hk (by omega),
    rate_pos (by omega) p.2.1,?_,(lo_bound hk hr pop).trans_lt x,
    factor_pos _ _,rfl,rho_ratio hk hr pop⟩
  change 0 < lo r (n-r)
  rw [lo,p.1]
  exact div_pos (by exact_mod_cast (by omega : 0 < r-1))
    (by exact_mod_cast (by omega : 0 < k*r-1-1))

theorem Basic.q (d : Basic a) {e : ℝ} (he : 0 ≤ e) : 0 < a.q e := by
  have p := d.rho
  exact div_pos (add_pos_of_pos_of_nonneg d.B0
    (div_nonneg (mul_nonneg d.B1.le he) (add_pos one_pos p).le)) d.b0

theorem Basic.charge (d : Basic a) (u : Test a v) : 0 < a.charge := by
  have p : 0 < 1-a.xi := by linarith only [u.bound]
  exact div_pos (mul_pos u.theta (pow_pos d.B1 _))
    (mul_pos (mul_pos d.b0 (sub_pos.mpr d.c1)) p)

theorem Basic.size (d : Basic a) (u : Test a v) {e : ℝ}
    (he : 0 ≤ e) (hf : e < 1) : 0 < a.size e :=
  add_pos_of_pos_of_nonneg (mul_pos d.b1 (sub_pos.mpr hf)) (mul_nonneg u.c0.le he)

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionTest

/- Erdos1020General/SectionBlend.lean -/
section SrcSectionBlend
/-! Affine interpolation and the binary quadratic test. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

def Flat (f : ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, f ((1-t)*x+t*y) = (1-t)*f x+t*f y

namespace Flat

variable {f g : ℝ → ℝ} {a b e : ℝ}

theorem ident : Flat (fun x => x) := fun _ _ _ => rfl
theorem const (a : ℝ) : Flat (fun _ => a) := by
  intro x y t
  ring

theorem add (h : Flat f) (j : Flat g) : Flat (fun x => f x + g x) := by
  intro x y t
  dsimp only
  rw [h,j]
  ring

theorem sub (h : Flat f) (j : Flat g) : Flat (fun x => f x - g x) := by
  intro x y t
  dsimp only
  rw [h,j]
  ring

theorem left {c : ℝ} (h : Flat f) : Flat (fun x => c*f x) := by
  intro x y t
  dsimp only
  rw [h]
  ring

theorem right {c : ℝ} (h : Flat f) : Flat (fun x => f x*c) := by
  intro x y t
  dsimp only
  rw [h]
  ring

theorem div {c : ℝ} (h : Flat f) : Flat (fun x => f x/c) := by
  intro x y t
  dsimp only
  rw [h]
  ring

theorem pair (h : Flat f) (x : ℝ) : f x = (1-x)*f 0+x*f 1 := by
  simpa only [mul_zero,zero_add,mul_one] using h 0 1 x

theorem positive (h : Flat f) (lo : a ≤ e) (hi : e ≤ b) (x : 0 < f a) (y : 0 < f b) :
    0 < f e := by
  rcases lo.eq_or_lt with rfl | l
  · exact x
  have p := sub_pos.mpr (l.trans_le hi)
  let t := (e-a)/(b-a)
  have ht : 0 < t := div_pos (sub_pos.mpr l) p
  have hu : t ≤ 1 := (div_le_one p).mpr (by linarith only [hi])
  have eq : e = (1-t)*a+t*b := by
    unfold t
    field_simp
    ring
  rw [eq,h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) x.le) (mul_pos ht y)

theorem negative (h : Flat f) (lo : a ≤ e) (hi : e ≤ b) (x : f a < 0) (y : f b < 0) :
    f e < 0 :=
  sub_pos.mp (((const 0).sub h).positive lo hi (sub_pos.mpr x) (sub_pos.mpr y))

end Flat

theorem quadratic {A B D x y : ℝ} (s : Quad A B D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (t : 0 < x+y) :
    0 < A*x^2+B*x*y+D*y^2 := by
  obtain ⟨a,d,m⟩ := s
  rcases hy.eq_or_lt with h | h
  · subst y
    simp only [add_zero] at t
    simpa using mul_pos a (pow_pos t 2)
  rcases m with g | g
  · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg a.le (sq_nonneg _))
      (mul_nonneg (mul_nonneg g.le hx) hy)) (mul_pos d (pow_pos h _))
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 4*A)
  have p := mul_pos (sub_pos.mpr g) (pow_pos h 2)
  linarith only [sq_nonneg (2*A*x+B*y),p]

theorem diagonal {f : ℝ → ℝ → ℝ} (l : ∀ i, Flat (f i)) (r : ∀ j, Flat (fun i => f i j))
    (q : Quad (f 0 0) (f 0 1+f 1 0) (f 1 1)) {i : ℝ} (h : 0 ≤ i) (k : i ≤ 1) :
    0 < f i i := by
  have p := quadratic q (sub_nonneg.mpr k) h (by linarith)
  rw [(r i).pair i,(l 0).pair i,(l 1).pair i]
  linarith only [p]

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionBlend

/- Erdos1020General/SectionAffine.lean -/
section SrcSectionAffine
/-! The polarized cost is separately affine in the gap and both copies of
the last degree. The two remaining affine prices also use only endpoint checks. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

open Factors

theorem Flat.opposite {f : ℝ → ℝ} (h : Flat f) : Flat (fun x => -f x) := by
  intro x y t
  dsimp only
  rw [h]
  ring

local macro "affine_cost" : tactic =>
  `(tactic| repeat' first
    | exact Flat.ident
    | exact Flat.const _
    | apply Flat.opposite
    | apply Flat.add
    | apply Flat.sub
    | apply Flat.left
    | apply Flat.right
    | apply Flat.div)

theorem flat_q (a : Factors ℝ) : Flat a.q := by
  unfold q
  affine_cost

theorem flat_pi (a : Factors ℝ) : Flat a.pi := by
  unfold pi
  affine_cost

theorem flat_top (a : Factors ℝ) (v : Advice ℝ) : Flat (a.top v) := by
  unfold Factors.top Factors.mu Factors.base Factors.pi Factors.q
  affine_cost

theorem flat_first (a : Factors ℝ) (v : Advice ℝ) (e j : ℝ) :
    Flat (fun i => a.polar v e i j) := by
  unfold Factors.polar Factors.sideCost Factors.crossFloor Factors.energyLoss Factors.hbar
  dsimp only
  affine_cost

theorem flat_second (a : Factors ℝ) (v : Advice ℝ) (e i : ℝ) :
    Flat (a.polar v e i) := by
  unfold Factors.polar Factors.sideCost Factors.crossFloor Factors.energyLoss Factors.hbar
  dsimp only
  affine_cost

theorem flat_gap (a : Factors ℝ) (v : Advice ℝ) (i j : ℝ) :
    Flat (fun e => a.polar v e i j) := by
  unfold Factors.polar Factors.sideCost Factors.crossFloor Factors.energyLoss
    Factors.base Factors.pi Factors.q
  dsimp only
  affine_cost

theorem flat_line (a : Factors ℝ) (v : Advice ℝ) : Flat (a.lineMargin v) := by
  unfold lineMargin Factors.price Factors.top Factors.mu Factors.base Factors.pi Factors.q
  dsimp only
  affine_cost

theorem flat_dist (a : Factors ℝ) (v : Advice ℝ) : Flat (a.distMargin v) := by
  unfold distMargin Factors.top Factors.mu Factors.base Factors.pi Factors.q
  affine_cost

theorem Test.diag (u : Test a v) {e i : ℝ} (l : a.start ≤ e) (h : e ≤ 1)
    (j : 0 ≤ i) (k : i ≤ 1) : 0 < a.polar v e i i :=
  (flat_gap a v i i).positive l h
    (diagonal (flat_second _ _ _) (flat_first _ _ _) u.beginLow j k)
    (diagonal (flat_second _ _ _) (flat_first _ _ _) u.endLow j k)

theorem Test.below (u : Test a v) {e : ℝ} (h : e ≤ 1) (t : 0 < a.top v e) :
    e < cut := by
  by_contra! p
  exact ((flat_top a v).negative p h u.beginTop u.endTop).not_ge t.le

theorem Test.line (u : Test a v) {e : ℝ} (l : a.start ≤ e) (h : e ≤ cut) :
    0 < a.lineMargin v e :=
  (flat_line a v).positive l h u.beginPrice.1 u.endPrice.1

theorem Test.distance (u : Test a v) {e : ℝ} (l : a.start ≤ e) (h : e ≤ cut) :
    0 < a.distMargin v e :=
  (flat_dist a v).positive l h u.beginPrice.2.1 u.endPrice.2.1

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionAffine

/- Erdos1020General/SectionTangent.lean -/
section SrcSectionTangent
/-! A tangent to the reciprocal square reduces the last price to two endpoints. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem tangent {u c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (test : c < x^2*u) :
    0 < y^3*u-c*(3*y-2*x) := by
  apply pos_of_mul_pos_right _ (sq_nonneg x)
  have f := mul_pos (pow_pos hy 3) (sub_pos.mpr test)
  have g : 0 ≤ c*(y+2*x)*(y-x)^2 := by positivity
  linarith only [f,g]

theorem cubic {q : ℝ → ℝ} {a b e c d : ℝ} (f : Flat q)
    (l : a ≤ e) (h : e ≤ b) (ha : 0 < q a) (hb : 0 < q b) (he : 0 < q e)
    (hc : 0 ≤ c) (ta : c < d*(q a)^2*(1-a)) (tb : c < d*(q b)^2*(1-b)) :
    c < d*(q e)^2*(1-e) := by
  have p : Flat (fun x => (q e)^3*(d*(1-x))-c*(3*q e-2*q x)) :=
    Flat.sub (Flat.left (Flat.left (Flat.sub (Flat.const _) Flat.ident)))
      (Flat.left (Flat.sub (Flat.const _) (Flat.left f)))
  have A := tangent (u := d*(1-a)) hc ha he (by linarith only [ta])
  have B := tangent (u := d*(1-b)) hc hb he (by linarith only [tb])
  have g := p.positive l h A B
  apply (mul_lt_mul_iff_right₀ he).mp
  linarith only [g]

theorem cut_lt : cut < 1 := by norm_num [cut]

theorem Basic.normCap (p : Basic a) (u : Test a v) : 0 < a.normCap := by
  have h := p.size u u.left.le (u.right.trans cut_lt)
  exact div_pos (mul_pos (pow_pos (pow_pos p.B1 2) 2) h)
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (pow_pos (pow_pos p.b0 2) 2)) (add_pos u.c0 h))

theorem Test.product (u : Test a v) (p : Basic a) {e : ℝ} (l : a.start ≤ e)
    (h : e ≤ cut) :
    ((1-a.B)/a.F)^2*a.normCap < 4*a.charge*v.prod*(a.q e)^2*(1-e) := by
  have t := p.q u.left.le
  exact cubic (flat_q a) l h t (p.q (u.left.le.trans u.right.le)) (p.q (u.left.le.trans l))
    (mul_nonneg (sq_nonneg _) (p.normCap u).le)
    (sub_pos.mp u.beginPrice.2.2) (sub_pos.mp u.endPrice.2.2)

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionTangent

/- Erdos1020General/SectionFront.lean -/
section SrcSectionFront
/-! The quadratic test gives a strict lower bound on the two nonnegative
payments, with a credit for the squared norm. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

def Front (a : Factors ℝ) (v : Advice ℝ) (s : Numbers) :=
  (1-s.e)*a.base v s.e + a.x*a.charge*s.j2 < s.m+(1-a.B)*s.p

theorem Basic.scaled (d : Basic a) (u : Test a v) :
    (1-a.xi)*(a.x*a.charge) = a.xi*((1-a.B)^2/a.b)/(1-a.c) := by
  have p : 0 < 1-a.xi := by linarith only [u.bound]
  change (1-a.xi)*(a.x*(a.theta*(1-a.B)^2/(a.b*(1-a.c)*(1-a.xi)))) = _
  have b := d.b0
  have c := sub_pos.mpr d.c1
  field_simp
  rw [d.xi]

theorem front_real (d : Basic a) (u : Test a v) {i : ℝ} (p : 0 ≤ s.p)
    (e : s.e < 1) (strict : 0 < a.polar v s.e i i)
    (bound : a.d/a.b *((1-s.e)*a.sideCost v s.e i i) -
      a.xi*(-a.zeta*(1-s.e))*((1-a.b)*(1-s.e)-(1-a.B)*s.e) +
      a.xi*((1-a.B)^2/a.b)*((s.j2-a.c*(1-s.e)*(s.e-a.pi s.e))/(1-a.c)) ≤
      (1-a.xi)*s.m + a.xi*(1-a.B)*s.p) : Front a v s := by
  have z : 0 < 1-a.xi := by linarith only [u.bound]
  have h := mul_pos (sub_pos.mpr e) strict
  change 0 < (1-s.e)*(a.d/a.b*a.sideCost v s.e i i +
    a.xi*a.zeta*((1-a.b)*(1-s.e)-(1-a.B)*s.e) -
    a.xi*((1-a.B)^2/a.b)*(a.c*(s.e-a.pi s.e)/(1-a.c))-(1-a.xi)*a.base v s.e) at h
  have g := mul_nonneg (sub_nonneg.mpr u.bound.le) (mul_nonneg d.B1.le p)
  unfold Front
  apply (mul_lt_mul_iff_right₀ z).mp
  rw [mul_add,← mul_assoc (1-a.xi) (a.x*a.charge),d.scaled u]
  simp only [div_eq_mul_inv] at bound h ⊢
  linarith only [h,bound,g]

theorem Necessary.front (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) : Front (actual n k r) v s := by
  let a := actual n k r
  let h := densityH k r s.e
  have hh : 0 < h := mul_pos d.b1 (sub_pos.mpr t.open_end)
  let i := s.last / h
  have le : i ≤ 1 := (div_le_one hh).mpr t.last1
  have eq : s.last = (1-s.e)*((1-a.b)*i) := by
    rw [← mul_assoc,mul_comm (1-s.e)]
    exact (mul_div_cancel₀ _ hh.ne').symm
  have g := t.low v.w u.w0 u.w1
  unfold Lower at g
  dsimp only at g
  rw [eq,side_eq,slack_eq] at g
  exact front_real d u t.p0 t.open_end
    (u.diag t.normal t.open_end.le (div_nonneg t.last0 hh.le) le) g

theorem Front.both (f : Front a v s) (d : Basic a) (p : 0 ≤ s.p) :
    (1-s.e)*a.base v s.e + a.x*a.charge*s.j2 < s.m+s.p :=
  lt_of_lt_of_le f (add_le_add_right (mul_le_of_le_one_left p (sub_le_self _ d.B0.le)) _)

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionFront

/- Erdos1020General/SectionRoof.lean -/
section SrcSectionRoof
/-! Subtract the strict payment bound from the total variance and retain
the dependence on the gap. A positive remainder forces the gap below the cut. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem roof_real {u F T D b x E z m : ℝ} (hb : 0 < b) (hx : 0 < 1-x^2)
    (low : u*F < m) (cost : b^2*(T+D) ≤ E*u)
    (upper : m ≤ b*(T+x^2*D) - z*u) :
    D < u*((E/b - z - F)/(b*(1-x^2))) := by
  have v : b*(T+D) ≤ E/b*u := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith only [cost]
  rw [← mul_div_assoc,lt_div_iff₀ (mul_pos hb hx)]
  linarith only [v,low,upper]

theorem Necessary.roof (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) :
    s.D < (1-s.e)*(actual n k r).top v s.e := by
  let a := actual n k r
  let E := a.b*(1-a.b)+(a.B-a.b)^2*s.e-a.B^2*a.pi s.e
  have f := t.front d u
  have low : (1-s.e)*a.base v s.e < s.m+(1-a.B)*s.p :=
    lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg (mul_pos d.x0 (d.charge u)).le t.j0)) f
  have hx : 0 < 1-a.x^2 := by
    have z := mul_pos (sub_pos.mpr d.x1) (add_pos one_pos d.x0)
    change 0 < (1-a.x)*(1+a.x) at z
    linarith only [z]
  have high := t.total
  rw [slack_eq] at high
  have h : s.m+(1-a.B)*s.p ≤
      a.b*(s.v+a.x^2*s.D)-a.mu s.e*a.zeta*(1-s.e) := by
    change s.m+(1-a.B)*s.p ≤
      a.b*(s.v+a.x^2*s.D)+a.mu s.e*(-a.zeta*(1-s.e)) at high
    linarith only [high]
  exact roof_real (E := E) (T := s.v) d.b0 hx low t.variance h

theorem Necessary.below (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) : s.e < cut :=
  u.below t.open_end.le
    (pos_of_mul_pos_right (t.d0.trans_lt (t.roof d u)) (sub_nonneg.mpr t.open_end.le))

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionRoof

/- Erdos1020General/SectionMixedPrice.lean -/
section SrcSectionMixedPrice
/-! Use the free parameter in the mixed estimate at a prescribed rational
slope. The remaining comparison in the gap is affine. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem price_real {c d b B p z t e u y H D P : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    (ht : 0 < t) (hb : 0 < b) (hB : 0 < B) (hP : 0 ≤ P) (hD : D ≤ u*H)
    (h : 2*(d*b*t)*(b*(1+c)*y + c*(B*u*p-(B-b)*e*u-b*(P-e*(-z*u)))) ≤
      (d*b*t)^2*(u*(e-p))+d^2*(b^2*D)) :
    B*y ≤ u*(B/(1+c) * (d*(t*(e-p)+H/t)/2 + c*((z+(B-b)/b)*e-B/b*p))) + B*P := by
  let L := d*(t*(e-p)+H/t)/2 + c*((z+(B-b)/b)*e-B/b*p)
  have hc' : 0 < 1+c := by positivity
  have a : 0 < 2*d*b^2*t := by positivity
  have q : 2*d*b^2*t*(u*L) =
      (d*b*t)^2*(u*(e-p))+d^2*(b^2*(u*H)) -
      2*(d*b*t)*c*(B*u*p-(B-b)*e*u-b*(e*z*u)) := by
    unfold L
    field_simp
    ring
  have g : (1+c)*(y-P) ≤ u*L := by
    apply (mul_le_mul_iff_right₀ a).mp
    rw [q]
    have w := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ d^2*b^2)
    linarith only [h,w,mul_nonneg a.le hP]
  have f := mul_le_mul_of_nonneg_left g (div_pos hB hc').le
  calc
    B*y = B/(1+c)*((1+c)*(y-P)) + B*P := by field_simp; ring
    _ ≤ B/(1+c)*(u*L) + B*P := by gcongr
    _ = _ := by change _ = u*(B/(1+c)*L) + B*P; ring

theorem Basic.low (d : Basic a) : 0 ≤ a.halfLow :=
  (div_pos (mul_pos d.c0 (sub_pos.mpr d.x1)) (by norm_num : (0:ℝ) < 2)).le

theorem Basic.high (d : Basic a) : 0 < a.halfHigh :=
  div_pos (mul_pos d.c0 (add_pos one_pos d.x0)) (by norm_num : (0:ℝ) < 2)

theorem Necessary.price (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) :
    let a := actual n k r
    a.B*s.vj ≤ (1-s.e)*a.price v s.e + a.B*s.p := by
  intro a
  have f := t.mixed (a.halfHigh*a.b*v.t) (mul_pos (mul_pos d.high d.b0) u.t).le
  rw [slack_eq] at f
  exact price_real (p := a.pi s.e) (z := a.zeta) d.low d.high u.t d.b0 d.B0
    t.p0 (t.roof d u).le f

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionMixedPrice

/- Erdos1020General/SectionNormPrice.lean -/
section SrcSectionNormPrice
/-! Apply the squared norm estimate with its largest allowed coefficient.
The product price then pays for the mixed term by a single square. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem norm_real {C K L b A Z J : ℝ} (hc : 0 < C) (hk : 0 < K) (kl : K ≤ L)
    (hb : 0 < b) (hj : 0 ≤ J) (test : 4*b^4*(C+K)*Z^2 ≤ A^4*K*J) :
    Z^2 ≤ A^4*L/(4*b^4*(C+L))*J := by
  have hl := hk.trans_le kl
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (add_pos hc hk)).mp
  have u := mul_le_mul_of_nonneg_left test (add_pos hc hl).le
  have w := mul_le_mul_of_nonneg_left kl (by positivity : 0 ≤ A^4*C*J)
  linarith only [u,w]

theorem Necessary.norm_limit (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) :
    s.jz^2 ≤ (actual n k r).normCap*s.j2 := by
  let a := actual n k r
  have h := d.size u (u.left.le.trans t.normal) t.open_end
  have up : a.size s.e ≤ a.size a.start := by
    change (1-a.b)*(1-s.e)+a.C*s.e ≤ (1-a.b)*(1-a.start)+a.C*a.start
    have f : 0 ≤ (1-a.b-a.C)*(s.e-a.start) :=
      mul_nonneg (sub_nonneg.mpr u.c1.le) (sub_nonneg.mpr t.normal)
    linarith only [f]
  have z := norm_real (A := 1-a.B) u.c0 h up d.b0 t.j0 (t.norm u.c0.le h)
  change s.jz^2 ≤ ((1-a.B)^2)^2*a.size a.start /
      (4*(a.b^2)^2*(a.C+a.size a.start))*s.j2
  rw [← pow_mul,← pow_mul]
  exact z

theorem product_real {A N J Z C q p u : ℝ} (hJ : 0 ≤ J) (hC : 0 < C)
    (hq : 0 < q) (hp : 0 < p) (hu : 0 < u) (norm : Z^2 ≤ N*J)
    (test : A^2*N < 4*C*p*q^2*u) :
    -(q*C*J+q*u*p) ≤ A*Z := by
  have a := mul_le_mul_of_nonneg_left norm (sq_nonneg A)
  have b := mul_le_mul_of_nonneg_right test.le hJ
  have h : (A*Z)^2 ≤ (q*C*J+q*u*p)^2 := by
    linarith only [a,b,sq_nonneg (q*C*J-q*u*p)]
  have g : |A*Z| ≤ q*C*J+q*u*p :=
    (sq_le_sq.mp h).trans_eq (abs_of_nonneg (by positivity))
  exact (abs_le.mp g).1

theorem Necessary.product (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) :
    let a := actual n k r
    let q := a.q s.e;
    -(q*a.charge*s.j2 + q*(1-s.e)*v.prod) ≤ (1-a.B)/a.F*s.jz := by
  intro a q
  exact product_real t.j0 (d.charge u) (d.q (u.left.le.trans t.normal)) u.prod
    (sub_pos.mpr t.open_end) (t.norm_limit d u) (u.product d t.normal (t.below d u).le)

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionNormPrice

/- Erdos1020General/SectionVerdict.lean -/
section SrcSectionVerdict
/-! Combining the strict lower payment and the three prices excludes a
feasible tuple. This theorem applies to any choice of rational advice. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem upper_real {d q x A F Y z u j D t w : ℝ} (hd : 0 < d) (hu : 0 < u)
    (ratio : d/(1+d) = x/F) (limit : D < u*t)
    (price : 0 < 4*q*x*w-(x^2*t+u*z^2))
    (h : (1+d)*q*Y + d*A*j ≤ (1+d)/4*(x^2*D+(-z*u)^2)) :
    q*Y + x*(A/F*j) ≤ q*x*w*u := by
  have eq : (1+d)*(x*(A/F*j)) = d*A*j := by
    calc
      _ = (1+d)*(x/F)*A*j := by ring
      _ = _ := by rw [← ratio,mul_div_cancel₀ _ (by positivity)]
  have g : q*Y + x*(A/F*j) ≤ (x^2*D+(-z*u)^2)/4 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+d)).mp
    rw [mul_add,eq]
    linarith only [h]
  linarith only [g,mul_le_mul_of_nonneg_left limit.le (sq_nonneg x),mul_pos hu price]

theorem incompatible {q x w z b B e u M P V J C Y pi price gamma : ℝ}
    (hq : 0 < q) (hx : 0 < x) (hu : 0 < u)
    (low : u*(b*q-(1+B*e)*z+x*gamma)+x*C*J < M+P)
    (high : q*(M+(1+B)*P-b*q*u-(1+B*e)*(-z*u)-B*V)+x*Y ≤ q*x*w*u)
    (mix : B*V ≤ u*price+B*P)
    (prod : -(q*C*J+q*u*pi) ≤ Y)
    (line : 0 < x*(gamma-w-pi)-price) : False := by
  linarith only [high,mul_lt_mul_of_pos_left low hq,mul_le_mul_of_nonneg_left mix hq.le,
    mul_le_mul_of_nonneg_left prod hx.le,mul_pos (mul_pos hq hu) line]

theorem verdict (d : Basic (actual n k r)) (u : Test (actual n k r) v) :
    Finish n k r := by
  intro s t
  let a := actual n k r
  let q := a.q s.e
  let Y := s.m+(1+a.B)*s.p-a.b*q*(1-s.e)-(1+a.B*s.e)*(-a.zeta*(1-s.e))-a.B*s.vj
  have h := t.high
  rw [slack_eq] at h
  have p := sub_pos.mpr t.open_end
  have l := (t.below d u).le
  have g := upper_real (A := 1-a.B) (q := q) (Y := Y) (j := s.jz)
    (z := a.zeta) (w := v.dist) d.rho p d.ratio (t.roof d u) (u.distance t.normal l) h
  exact incompatible (B := a.B) (b := a.b) (C := a.charge) (z := a.zeta) (e := s.e)
    (V := s.vj) (gamma := v.gamma) (pi := v.prod) (price := a.price v s.e)
    (d.q (u.left.le.trans t.normal)) d.x0 p ((t.front d u).both d t.p0)
    g (t.price d u) (t.product d u) (u.line t.normal l)

open Traces.Pencil Parameters

theorem finite_test (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (u : Test (Factors.params (Traces.Pencil.Calc.form (exactInputs k r))) v) :
    Finish n k r := by
  apply verdict (basic hk hr pop) (v := v)
  rwa [actual_eq hk hr pop]

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionVerdict

/- Erdos1020General/SectionChecks.lean -/
section SrcSectionChecks
/-! The scalar tests as a finite list of disjunctions. The only choices
are the two possible sufficient conditions for each binary quadratic. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

structure Hint where
  w : ℕ
  gamma : ℕ
  t : ℕ
  dist : ℕ
  prod : ℕ

abbrev Tests (α : Type) := List (α × α)

section
variable {α : Type} [r : Arithmetic α]
open scoped Arithmetic
open Arithmetic

def Hint.read (h : Hint) : Advice α :=
  ⟨r.number h.w/100,r.number h.gamma/1000000,r.number h.t/1000,
    r.number h.dist/1000000,r.number h.prod/1000000⟩

def sign (x : α) := (x,x)

def ends (a : Factors α) (v : Advice α) (e : α) : Tests α :=
  let A := a.polar v e 0 0
  let B := a.polar v e 0 1 + a.polar v e 1 0
  let D := a.polar v e 1 1
  [sign A,sign D,(B,4*A*D-Arithmetic.square B)]

def costs (a : Factors α) (v : Advice α) (e : α) : Tests α :=
  [sign (a.lineMargin v e),sign (a.distMargin v e),sign (a.prodMargin v e)]

def tests (q : Data α) (h : Hint) : Tests α :=
  let v : Advice α := h.read
  let a := Factors.params q
  let k := 12/25
  [sign v.t,sign v.dist,sign v.prod,sign a.theta,sign (1-2*a.xi),
   sign a.C,sign (1-a.b-a.C),sign a.start,sign (k-a.start)] ++
  ends a v a.start ++ ends a v 1 ++
  [sign (-a.top v k),sign (-a.top v 1)] ++ costs a v a.start ++ costs a v k

end

def passes {α : Type} [Arithmetic α] (pos : α → Bool) (q : Data α) (h : Hint) :=
  decide (h.w ≤ 100) && (tests q h).all (fun t => pos t.1 || pos t.2)

noncomputable section
attribute [local instance] reals

def Good (x : Tests ℝ) := ∀ t ∈ x, 0 < t.1 ∨ 0 < t.2

theorem ends_ok {a : Factors ℝ} {v : Advice ℝ} {e : ℝ} (p : Good (ends a v e)) :
    End a v e := by
  let f := a.polar v e
  change Good [(f 0 0,f 0 0),(f 1 1,f 1 1),
    (f 0 1+f 1 0,4*f 0 0*f 1 1-(f 0 1+f 1 0)^2)] at p
  simp [Good] at p
  exact ⟨p.1,p.2.1,p.2.2⟩

theorem costs_ok {a : Factors ℝ} {v : Advice ℝ} {e : ℝ} (p : Good (costs a v e)) :
    Costs a v e := by simpa [Good,costs,sign,Costs] using p

theorem Good.both {x y : Tests ℝ} (p : Good (x++y)) : Good x ∧ Good y :=
  List.forall_mem_append.mp p

theorem tests_ok {q : Data ℝ} {h : Hint} (w : h.w ≤ 100) (p : Good (tests q h)) :
    Test (Factors.params q) h.read := by
  let v : Advice ℝ := h.read
  let a := Factors.params q
  have t := p.both
  have m := t.1.both
  have j := m.1.both
  have l := j.1.both
  have f := l.1.both
  have left := f.1
  have right := j.2
  change Good [(v.t,v.t),(v.dist,v.dist),(v.prod,v.prod),(a.theta,a.theta),
    (1-2*a.xi,1-2*a.xi),(a.C,a.C),(1-a.b-a.C,1-a.b-a.C),
    (a.start,a.start),(cut-a.start,cut-a.start)] at left
  change Good [(-a.top v cut,-a.top v cut),(-a.top v 1,-a.top v 1)] at right
  simp [Good] at left right
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,p₉⟩ := left
  have eq : v.w = (h.w:ℝ)/100 := by
    change realNumber h.w/100 = _
    rw [realNumber_eq]
  refine ⟨?_,?_,p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,p₉,
    ends_ok f.2,ends_ok l.2,right.1,right.2,costs_ok m.2,costs_ok t.2⟩
  · change 0 ≤ v.w
    rw [eq]
    positivity
  · change v.w ≤ 1
    rw [eq,div_le_one (by norm_num : (0:ℝ) < 100)]
    exact_mod_cast w

end

end Erdos1020.Slice.Ordered.Sections
end SrcSectionChecks
