module

public import Vendor.Adapted.Far05SectionTest
public import Vendor.Erdos1020General.Group08WeightProduct
public import Vendor.Erdos1020General.PencilFront

@[expose] public section

/- Adapted from Rasmus Hjulskov, v2.0.0, MIT. See Vendor/README.md.
The scalar table and inequalities are checked in the kernel. -/

/- Erdos1020General/SectionTransfer.lean -/
section SrcSectionTransfer
/-! Transfer the two projections of a single run to any sound arithmetic. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

def mapped {α β : Type} (f : α → β) (l : Tests α) : Tests β :=
  l.map (fun x => (f x.1,f x.2))

section
variable {α : Type} [Arithmetic α] {R : α → ℝ → Prop} {p : Data α} {q : Data ℝ}
variable {h : Hint}

set_option maxHeartbeats 2000000 in
theorem extract_a (s : Sound R) (t : Related R p q) (h : Hint) :
    mapped Link.code (@tests (Link R) (Link.via s) t.link h) = tests p h := by rfl

set_option maxHeartbeats 2000000 in
theorem extract_b (s : Sound R) (t : Related R p q) (h : Hint) :
    mapped Link.value (@tests (Link R) (Link.via s) t.link h) = @tests ℝ reals q h := by rfl

attribute [local instance] reals

theorem passes_ok {pos : α → Bool} (s : Sound R)
    (test : ∀ a x, R a x → pos a = true → 0 < x)
    (t : Related R p q) (ok : passes pos p h = true) :
    Test (Factors.params q) h.read := by
  rw [passes,Bool.and_eq_true,decide_eq_true_eq,← extract_a s t] at ok
  apply tests_ok ok.1
  rw [← extract_b s t]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have g := List.all_eq_true.mp ok.2 _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  rw [Bool.or_eq_true] at g
  exact g.imp (test _ _ z.1.yes) (test _ _ z.2.yes)

end

end Erdos1020.Slice.Ordered.Sections
end SrcSectionTransfer

/- Erdos1020General/SectionScale.lean -/
section SrcSectionScale
/-! Factoring out x from the two costs makes it possible to include x = 0
in an enclosing interval. A previous weight-ratio bound absorbs the remaining square. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

section
variable {α : Type} [Arithmetic α]
open scoped Arithmetic
open Arithmetic

def Factors.loRate (a : Factors α) := a.R/(1-2*a.x*a.y)*(1-a.x)/2
def Factors.hiRate (a : Factors α) := a.R/(1-2*a.x*a.y)*(1+a.x)/2

def Factors.ratePrice (a : Factors α) (v : Advice α) (e : α) :=
  let B := a.B
  let b := a.b
  B/(1+a.halfLow) * (a.hiRate*(v.t*(e-a.pi e)+a.top v e/v.t)/2 +
    a.loRate*((a.zeta+(B-b)/b)*e-B/b*a.pi e))

def Factors.rateLine (a : Factors α) (v : Advice α) (e : α) :=
  v.gamma-v.dist-v.prod-a.ratePrice v e

def Factors.rateDist (a : Factors α) (v : Advice α) (e : α) :=
  4*a.q e*v.dist - a.x*(a.top v e+(1-e))

end

noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ}

structure Scale (a : Factors ℝ) : Prop where
  x0 : 0 < a.x
  edge : a.c = a.x*a.R/(1-2*a.x*a.y)
  square : a.zeta^2 ≤ a.x^2

theorem scaling (hk : 4 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    Scale (actual n k r) := by
  have b := basic (by omega) hr pop
  refine ⟨b.x0,lo_eq (by omega) hr pop,?_⟩
  let p := lowWeight (k+1) r
  let D := lowWeight k r - p
  have d0 : 0 ≤ D := (show 0 ≤ 1/(6*(k:ℝ)*(k+1)) by positivity).trans
    (Weights.delta (by omega) (by omega))
  have p0 : 0 < p := b.b0
  have d1 : D ≤ p*(xParam k)^2 := Weights.delta_cap hk (by omega)
  have x0 := x_pos (by omega : 2 ≤ k)
  have q : 0 < rate n r := b.rho
  have x : xParam k ≤ rate n r := by
    have e : xParam k / rate n r = gap k r := inverse_rate (by omega) (by omega) pop
    rw [← div_le_one q,e,gap]
    exact sub_le_self _ (by positivity)
  have upper : D/rate n r/p ≤ xParam k := by
    rw [div_le_iff₀ p0,div_le_iff₀ q]
    linarith only [d1,mul_le_mul_of_nonneg_left x (mul_pos p0 x0).le]
  exact pow_le_pow_left₀ (div_nonneg (div_nonneg d0 q.le) p0.le) upper 2

theorem Scale.line (d : Scale a) {e : ℝ} (h : 0 < a.rateLine v e) :
    0 < a.lineMargin v e := by
  have l : a.halfLow = a.x*a.loRate := by
    change a.c*(1-a.x)/2 = a.x*(a.R/(1-2*a.x*a.y)*(1-a.x)/2)
    rw [d.edge]
    ring
  have u : a.halfHigh = a.x*a.hiRate := by
    change a.c*(1+a.x)/2 = a.x*(a.R/(1-2*a.x*a.y)*(1+a.x)/2)
    rw [d.edge]
    ring
  have eq : a.price v e = a.x*a.ratePrice v e := by
    let B := a.B
    let b := a.b
    let p := v.t*(e-a.pi e)+a.top v e/v.t
    let q := (a.zeta+(B-b)/b)*e-B/b*a.pi e
    change B/(1+a.halfLow)*(a.halfHigh*p/2+a.halfLow*q) =
      a.x*(B/(1+a.halfLow)*(a.hiRate*p/2+a.loRate*q))
    rw [l,u]
    ring
  change 0 < a.x*(v.gamma-v.dist-v.prod)-a.price v e
  rw [eq,← mul_sub]
  exact mul_pos d.x0 h

theorem Scale.dist (d : Scale a) {e : ℝ} (he : e ≤ 1) (h : 0 < a.rateDist v e) :
    0 < a.distMargin v e := by
  change 0 < 4*a.q e*v.dist - a.x*(a.top v e+(1-e)) at h
  change 0 < 4*a.q e*a.x*v.dist - (a.x^2*a.top v e+(1-e)*a.zeta^2)
  linarith only [mul_pos d.x0 h,mul_le_mul_of_nonneg_left d.square (sub_nonneg.mpr he)]

end

end Erdos1020.Slice.Ordered.Sections
end SrcSectionScale

/- Erdos1020General/SectionWide.lean -/
section SrcSectionWide
/-! The scaled inequalities for large matching sizes use a single fixed
choice of prices. Sufficient conditions work all the way to the limit x = 0. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

def fixed : Hint := ⟨0,310000,750,25000,165000⟩

section
variable {α : Type} [Arithmetic α]
open scoped Arithmetic
open Arithmetic

def scaledCosts (a : Factors α) (v : Advice α) (e : α) : Tests α :=
  [sign (a.rateLine v e),sign (a.rateDist v e),sign (a.prodMargin v e)]

def wide (q : Data α) : Tests α :=
  let v : Advice α := fixed.read
  let a := Factors.params q
  let k := 12/25
  [sign v.t,sign v.dist,sign v.prod,sign a.theta,sign (1-2*a.xi),
   sign a.C,sign (1-a.b-a.C),sign a.start,sign (k-a.start)] ++
  ends a v a.start ++ ends a v 1 ++
  [sign (-a.top v k),sign (-a.top v 1)] ++ scaledCosts a v a.start ++ scaledCosts a v k

end

def runWide {α : Type} [Arithmetic α] (pos : α → Bool) (q : Data α) :=
  (wide q).all (fun t => pos t.1 || pos t.2)

noncomputable section
attribute [local instance] reals

theorem scaled_ok {a : Factors ℝ} {e : ℝ} {v : Advice ℝ} (s : Scale a) (l : e ≤ 1)
    (p : Good (scaledCosts a v e)) : Good (costs a v e) := by
  simp [Good,scaledCosts,sign] at p
  simp [Good,costs,sign]
  exact ⟨s.line p.1,s.dist l p.2.1,p.2.2⟩

theorem wide_ok {q : Data ℝ} (s : Scale (Factors.params q)) (p : Good (wide q)) :
    Test (Factors.params q) fixed.read := by
  let v : Advice ℝ := fixed.read
  let a := Factors.params q
  have t := p.both
  have m := t.1.both
  have f := m.1.both.1.both.1.both.1
  have le : a.start < cut := by
    have e : (cut-a.start,cut-a.start) ∈
        [sign v.t,sign v.dist,sign v.prod,sign a.theta,sign (1-2*a.xi),
          sign a.C,sign (1-a.b-a.C),sign a.start,sign (cut-a.start)] := by
      simp [sign]
    exact sub_pos.mp ((f _ e).elim id id)
  apply tests_ok (by decide : fixed.w ≤ 100)
  exact List.forall_mem_append.mpr
    ⟨List.forall_mem_append.mpr ⟨m.1,scaled_ok s (le.trans cut_lt).le m.2⟩,
      scaled_ok s cut_lt.le t.2⟩

variable {α : Type} [Arithmetic α] {R : α → ℝ → Prop} {p : Data α} {q : Data ℝ}

set_option maxHeartbeats 2000000 in
theorem wide_code (s : Sound R) (t : Related R p q) :
    mapped Link.code (@wide (Link R) (Link.via s) t.link) = wide p := by rfl

set_option maxHeartbeats 2000000 in
theorem wide_value (s : Sound R) (t : Related R p q) :
    mapped Link.value (@wide (Link R) (Link.via s) t.link) = @wide ℝ reals q := by rfl

theorem checked_wide {pos : α → Bool} (s : Sound R)
    (test : ∀ a x, R a x → pos a = true → 0 < x)
    (t : Related R p q) (ok : runWide pos p = true) : Good (wide q) := by
  rw [runWide,← wide_code s t] at ok
  rw [← wide_value s t]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have g := List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  rw [Bool.or_eq_true] at g
  exact g.imp (test _ _ z.1.yes) (test _ _ z.2.yes)

open Parameters

theorem finish_wide {k r : ℕ} (hk : 4 ≤ k) (hr : 3 ≤ r)
    (ok : Good (wide (Traces.Pencil.Calc.form (exactInputs k r)))) : Finish ((k+1)*r-1) k r := by
  have s := scaling hk hr rfl
  rw [actual_eq (show 2 ≤ k by omega) hr rfl] at s
  exact finite_test (by omega) hr rfl (wide_ok s ok)

end

end Erdos1020.Slice.Ordered.Sections
end SrcSectionWide

/- Erdos1020General/SectionAxes.lean -/
section SrcSectionAxes
/-! For bounded rank use a horizontal strip all the way to infinite matching
size. Only eight additional vertical strips meet the corner. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

open Parameters

def axisX (d r i j : ℕ) :=
  let _ : Arithmetic (Strip (d+1)) := Jet.ops Ball.span (d+1)
  runWide (fun a => (Jet.eval Ball.span (d+1) a).pos)
    (Traces.Pencil.Calc.horizontal r (interval d i j))

def axisY (d m i j : ℕ) :=
  let _ : Arithmetic (Strip (d+1)) := Jet.ops Ball.span (d+1)
  runWide (fun a => (Jet.eval Ball.span (d+1) a).pos)
    (Traces.Pencil.Calc.vertical m (interval d i j))

theorem axisX_ok {d r i j : ℕ} {t : ℝ} (h : |t| ≤ 1) (ok : axisX d r i j = true) :
    @Good (@wide ℝ reals (Traces.Pencil.Calc.form (lineX ((i:ℝ)/j+t*(1/j)) r))) := by
  let _ : Arithmetic (Strip (d+1)) := Jet.ops Ball.span (d+1)
  have f := (Jet.closed Ball.closed (Ball.span_fits h) (d+1)).toSound
  exact checked_wide f (pos := fun a => (Jet.eval Ball.span (d+1) a).pos)
    (fun _ _ w => (Jet.exact_eval Ball.closed.toSound (Ball.span_fits h) w).strict)
    (f.horizontal (interval_exact t d i j) r) ok

theorem axisY_ok {d k i j : ℕ} {t : ℝ} (h : |t| ≤ 1) (ok : axisY d k i j = true) :
    @Good (@wide ℝ reals (Traces.Pencil.Calc.form (lineY ((i:ℝ)/j+t*(1/j)) k))) := by
  let _ : Arithmetic (Strip (d+1)) := Jet.ops Ball.span (d+1)
  have f := (Jet.closed Ball.closed (Ball.span_fits h) (d+1)).toSound
  exact checked_wide f (pos := fun a => (Jet.eval Ball.span (d+1) a).pos)
    (fun _ _ w => (Jet.exact_eval Ball.closed.toSound (Ball.span_fits h) w).strict)
    (f.vertical (interval_exact t d i j) k) ok

theorem dx {k r : ℕ} (hk : 16 ≤ k) (hr : 3 ≤ r) (ok : axisX 0 r 1 32 = true) :
    Finish ((k+1)*r-1) k r := by
  have x := rec_pos (by omega : 1 ≤ k)
  have y : reciprocal k ≤ 1/16 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  apply finish_wide (by omega) hr
  rw [← lineX_eq (by omega) hr]
  have f := axisX_ok (t := 32*reciprocal k-1) (by rw [abs_le]; constructor <;> linarith) ok
  rw [show (↑(1:ℕ):ℝ)/↑(32:ℕ)+(32*reciprocal k-1)*(1/↑(32:ℕ)) = reciprocal k
    by norm_num; ring] at f
  exact f

theorem dy {k r : ℕ} (hk : 16 ≤ k) (hr : 24 ≤ r) (ok : axisY 1 k 1 48 = true) :
    Finish ((k+1)*r-1) k r := by
  obtain ⟨x,y⟩ := lt24 hr
  apply finish_wide (by omega) (by omega)
  rw [← lineY_eq (by omega) (by omega)]
  have f := axisY_ok (t := 48*reciprocal r-1) (by rw [abs_le]; constructor <;> linarith) ok
  rw [show (↑(1:ℕ):ℝ)/↑(48:ℕ)+(48*reciprocal r-1)*(1/↑(48:ℕ)) = reciprocal r
    by norm_num; ring] at f
  exact f

end Erdos1020.Slice.Ordered.Sections
end SrcSectionAxes
