module

public import Vendor.Erdos1020General.Group36PencilActual

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/PencilConnect.lean -/
section FilePencilConnect
/-! The arithmetic program computes the signs in the preceding matrix theorem. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

noncomputable section
open Parameters

def form (q : Inputs) : Data ℝ := ⟨q.x,q.y,q.b,q.B,q.change⟩

def signs (q : Inputs) (z : ℝ) :=
  let a := table q z
  let s := atScore q z
  [a.p.a,a.p.det,(a.mCost s).a,(a.mCost s).det,(a.W s).schur.a,
    (a.D0 s).schur.a,(a.D0 s).lastMinor,(a.V s).schur.a,(a.V s).lastMinor,a.beta,a.gamma,a.eta s]

def finish (q : Inputs) :=
  let (a,b,c,d,e,f,g) := coefficients (priceTest q 0) (priceTest q (1/3))
    (priceTest q (2/3)) (priceTest q 1)
  [a,b,c,d,e,f,g]

set_option maxHeartbeats 1500000 in
theorem step_eq (q : Inputs) (z : ℝ) :
    @step ℝ reals (form q) z = (signs q z, priceTest q z) := by rfl

theorem middle_eq (a b c d : ℝ) :
    @middle ℝ reals a b c d =
      (let (u,v,w,x,y,z,t) := coefficients a b c d
       [u,v,w,x,y,z,t]) := by rfl

theorem program_eq (q : Inputs) :
    @program ℝ reals (form q) = signs q 0 ++ signs q 1 ++ finish q := by
  simp only [program,step_eq,middle_eq]
  rfl

theorem endpoint {q : Inputs} {z : ℝ} (h : ∀ x ∈ signs q z, 0 < x) :
    (table q z).Strict (atScore q z) := by
  simp only [signs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩ := h
  exact ⟨⟨a,b⟩,⟨c,d⟩,e,f,g,i,j,k,l,m⟩

theorem last {q : Inputs} (h : ∀ x ∈ finish q, 0 < x) :
    passes (priceTest q 0) (priceTest q (1/3)) (priceTest q (2/3)) (priceTest q 1) := by
  unfold finish at h
  unfold passes
  generalize coefficients (priceTest q 0) (priceTest q (1/3))
    (priceTest q (2/3)) (priceTest q 1) = t at *
  rcases t with ⟨a,b,c,d,e,f,g⟩
  simpa using h

theorem by_reals (q : Inputs) (h : ∀ x ∈ @program ℝ reals (form q), 0 < x) : Signs q := by
  rw [program_eq] at h
  simp only [List.forall_mem_append] at h
  exact ⟨endpoint h.1.1,endpoint h.1.2,last h.2⟩

section
variable {α : Type} [Arithmetic α] {R : α → ℝ → Prop} {p : Data α} {q : Data ℝ}

set_option maxHeartbeats 2000000 in
theorem extract_code (s : Sound R) (h : Related R p q) :
    (@program (Link R) (Link.via s) h.link).map Link.code = program p := by rfl

set_option maxHeartbeats 2000000 in
theorem extract_value (s : Sound R) (h : Related R p q) :
    (@program (Link R) (Link.via s) h.link).map Link.value = @program ℝ reals q := by rfl

theorem check_sound {q : Inputs} {pos : α → Bool} (s : Sound R)
    (test : ∀ a x, R a x → pos a = true → 0 < x)
    (h : Related R p (form q)) (ok : check pos p = true) : Signs q := by
  apply by_reals
  rw [← extract_value s h]
  rw [check,← extract_code s h] at ok
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact test _ _ t.yes (List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨t,ht,rfl⟩))

end
end

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilConnect

/- Erdos1020General/PencilRatio.lean -/
section FilePencilRatio
/-! The division rule proves the denominator positive before charging the residual. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

namespace Ball

variable {a b : Ball} {x y z : ℝ}

theorem residual {x y A B c D u v : ℝ} (p : 0 < D) (f : |D*x-A| ≤ u)
    (g : |D*y-B| ≤ v) (d : v < B) :
    (B-v) * |D*(x/y)-c| ≤ D*u + |c| *v + |D*A-B*c| := by
  have e : B-v ≤ D*y := by linarith only [(abs_le.mp g).1]
  have h := (sub_pos.mpr d).trans_le e
  have i : y ≠ 0 := right_ne_zero_of_mul h.ne'
  refine (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans ?_
  rw [← abs_of_pos h,← abs_mul]
  rw [show D*y*(D*(x/y)-c) = (D*(D*x-A)+(-c)*(D*y-B)) + (D*A-B*c) by field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos p]
  exact add_le_add (mul_le_mul_of_nonneg_left f p.le) (mul_le_mul_of_nonneg_left g (abs_nonneg _))

theorem Fits.mul (u : a.Fits x) (v : b.Fits y) : (a.mul b).Fits (x*y) := by
  intro h
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
  let E := a.e*(gap b.l b.r+b.e)+gap a.l a.r*b.e
  have t : |unit*x*(unit*y)-a.center*b.center| ≤ E := by
    have e := Certificate.product_error (u i) (v j) (le_refl _) (le_refl _)
    simp only [E,Nat.cast_add,Nat.cast_mul,abs_gap]
    exact e
  have r : |a.center*b.center-unit*(a.mul b).center| ≤ unit := by
    have f := rounding (a.l*b.l+a.r*b.r) (a.l*b.r+a.r*b.l) unit (by decide)
    rw [show a.center*b.center =
        ((a.l*b.l+a.r*b.r:ℕ):ℝ)-((a.l*b.r+a.r*b.l:ℕ):ℝ) by
          simp only [center,Nat.cast_add,Nat.cast_mul]; ring]
    exact f
  apply le_of_mul_le_mul_left _ unit_pos
  rw [← abs_of_pos unit_pos,← abs_mul,abs_of_pos unit_pos]
  rw [show (unit:ℝ)*(unit*(x*y)-(a.mul b).center) =
      (unit*x*(unit*y)-a.center*b.center) + (a.center*b.center-unit*(a.mul b).center) by ring]
  refine (abs_add_le _ _).trans ((add_le_add t r).trans ?_)
  change (E:ℝ)+unit ≤ unit*((E/unit+2:ℕ):ℝ)
  have f := upper E unit (by decide)
  push_cast at f ⊢
  linarith only [f]

theorem Fits.divide (u : a.Fits x) (v : b.Fits y) (e : y ≠ 0 → z = x/y) :
    (a.div b).Fits z := by
  intro h
  simp only [Ball.div,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨i,j⟩,k⟩ := h
  let d := b.l-b.r
  let l := unit*a.l/d
  let r := unit*a.r/d
  let E := unit*a.e+gap l r*b.e+d
  have p := v.strict (by simp only [pos,Bool.and_eq_true,decide_eq_true_eq]; exact ⟨j,by omega⟩)
  have pos : 0 < d := by unfold d; omega
  have dc : (d:ℝ) = b.center := Nat.cast_sub (by omega : b.r ≤ b.l)
  have dy : (b.e:ℝ) < b.center := by rw [← dc]; exact_mod_cast k
  have sub : ((d-b.e:ℕ):ℝ) = b.center-b.e := by rw [Nat.cast_sub k.le,dc]
  have r0 : |unit*a.center-b.center*(a.div b).center| ≤ (d:ℝ) := by
    rw [← dc,show (unit:ℝ)*a.center = ((unit*a.l:ℕ):ℝ)-((unit*a.r:ℕ):ℝ) by
      simp only [center,Nat.cast_mul]; ring]
    exact rounding _ _ _ pos
  have r1 : |(a.div b).center| = (gap l r:ℝ) := (abs_gap _ _).symm
  rw [e p.ne']
  apply le_of_mul_le_mul_left _ (sub_pos.mpr dy)
  refine (residual unit_pos (u i) (v j) dy).trans ?_
  have hi := upper E (d-b.e) (Nat.sub_pos_of_lt k)
  rw [sub] at hi
  refine le_trans ?_ hi
  rw [r1]
  simp only [E,Nat.cast_add,Nat.cast_mul]
  exact add_le_add le_rfl r0

theorem closed : Closed Fits where
  number i := by rw [realNumber_eq]; exact one_fits i
  plus p q := p.add q
  minus p q := p.sub q
  times p q := p.mul q
  ratio p q := p.divide q (fun _ => rfl)
  opposite p := p.neg
  square p := by rw [sq]; exact p.mul p
  divide p q e := p.divide q e

theorem bad : (div (one 1) span).pos = false := by decide +kernel

end Ball

abbrev Strip (n : ℕ) := Jet Ball n

def jetCheck (n : ℕ) (p : Data (Strip n)) : Bool :=
  @check _ (Jet.ops Ball.span n) (fun u => (Jet.eval Ball.span n u).pos) p

theorem jet_valid {n : ℕ} {p : Data (Strip n)} {t : ℝ} {q : Parameters.Inputs}
    (ht : |t| ≤ 1) (h : Related (Jet.captures Ball.Fits t n) p (form q))
    (ok : jetCheck n p = true) : Signs q := by
  let _ : Arithmetic (Strip n) := Jet.ops Ball.span n
  exact check_sound (Jet.closed Ball.closed (Ball.span_fits ht) n).toSound
    (pos := fun a => (Jet.eval Ball.span n a).pos)
    (fun _ _ w => (Jet.exact_eval Ball.closed.toSound (Ball.span_fits ht) w).strict) h ok

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilRatio

/- Erdos1020General/PencilStrip.lean -/
section FilePencilStrip
/-! The two univariate products and their divided difference over any sound arithmetic. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Finset Parameters
variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop}

section code
open scoped Arithmetic
open Arithmetic

def reci (i : ℕ) : α := 1/A.number i
def denom (y d : α) := 1-d*y/(1-y)
def weight (y d : α) := d/denom y d

def product (f : ℕ → α) : ℕ → α
  | 0 => 1
  | i+1 => product f i * f i

def varying (r : ℕ) (x : α) := product (fun i => 1-1/(A.number r+A.number i*x)) r
def other (m : ℕ) (y : α) := product (fun i => 1-1/(A.number m-(A.number i+1)*y)) (m-1)

def delta (r : ℕ) (x : α) : ℕ → α
  | 0 => 0
  | i+1 =>
    let u := A.number r+A.number i*x
    let h := A.number i/((u-1)*(u-A.number r*x))
    let q := delta r x i
    q + (1+square x*q)*h

def output (x y d D p : α) : Data α :=
  ⟨x,y,weight y d,weight y D,(1-x*y)*x*p/(denom y d*denom y D)⟩

def horizontal (r : ℕ) (x : α) :=
  let d := varying r x
  let q := delta r x r
  output x (reci r) d (d*(1+square x*q)) (d*q)

def vertical (m : ℕ) (y : α) : Data α :=
  let b := weight y (other (m+1) y)
  let B := weight y (other m y)
  ⟨reci m,y,b,B,(B-b)*(A.number m-y)⟩

end code

namespace Sound

variable (s : Sound R)
include s

theorem num (n : ℕ) : R (A.number n) (n:ℝ) := realNumber_eq n ▸ s.number n
theorem one : R (A.number 1) 1 := s.number 1
theorem reci (i : ℕ) : R (Calc.reci i) (reciprocal i) := s.ratio s.one (s.num i)

theorem product (f : ℕ → α) (g : ℕ → ℝ) (p : ∀ i, R (f i) (g i)) (n : ℕ) :
    R (Calc.product f n) (∏ i ∈ range n, g i) := by
  induction n with
  | zero => rw [prod_range_zero]; exact s.one
  | succ n ih => rw [prod_range_succ]; exact s.times ih (p n)

theorem weight {a b : α} {x y : ℝ} (p : R a x) (q : R b y) :
    R (Calc.weight a b) (Parameters.weight x y) :=
  s.ratio q (s.minus s.one (s.ratio (s.times q p) (s.minus s.one p)))

theorem varying {a : α} {x : ℝ} (p : R a x) (r : ℕ) :
    R (Calc.varying r a) (varyingRows x r) :=
  s.product _ _ (fun i => s.minus s.one
    (s.ratio s.one (s.plus (s.num r) (s.times (s.num i) p)))) r

theorem other {a : α} {y : ℝ} (p : R a y) (m : ℕ) :
    R (Calc.other m a) (varyingRank m y) :=
  s.product _ _ (fun i => s.minus s.one
    (s.ratio s.one (s.minus (s.num m) (s.times (s.plus (s.num i) s.one) p)))) (m-1)

theorem delta {a : α} {x : ℝ} (p : R a x) (r i : ℕ) :
    R (Calc.delta r a i) (quotient x r i) := by
  induction i with
  | zero => exact s.number 0
  | succ i ih =>
    have u := s.plus (s.num r) (s.times (s.num i) p)
    have h := s.ratio (s.num i) (s.times (s.minus u s.one) (s.minus u (s.times (s.num r) p)))
    exact s.plus ih (s.times (s.plus s.one (s.times (s.square p) ih)) h)

theorem output {a b c d t : α} {x y u v z : ℝ} (p : R a x) (q : R b y)
    (e : R c u) (f : R d v) (g : R t z) :
    Related R (Calc.output a b c d t) (form (join x y (pack x y u v z) (0,0,0))) := by
  have du := s.minus s.one (s.ratio (s.times e q) (s.minus s.one q))
  have dv := s.minus s.one (s.ratio (s.times f q) (s.minus s.one q))
  exact ⟨p,q,s.weight q e,s.weight q f,s.ratio
    (s.times (s.times (s.minus s.one (s.times p q)) p) g) (s.times du dv)⟩

theorem horizontal {a : α} {x : ℝ} (p : R a x) (r : ℕ) :
    Related R (Calc.horizontal r a) (form (lineX x r)) := by
  have d := s.varying p r
  have t := s.delta p r r
  exact s.output p (s.reci r) d (s.times d (s.plus s.one (s.times (s.square p) t))) (s.times d t)

theorem vertical {a : α} {y : ℝ} (p : R a y) (m : ℕ) :
    Related R (Calc.vertical m a) (form (lineY y m)) := by
  have b := s.weight p (s.other p (m+1))
  have B := s.weight p (s.other p m)
  exact ⟨s.reci m,p,b,B,s.times (s.minus B b) (s.minus (s.num m) p)⟩

end Sound

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilStrip

/- Erdos1020General/PencilLine.lean -/
section FilePencilLine
/-! A reciprocal interval on the unit coordinate, split at its midpoint where necessary. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

def interval (d i j : ℕ) : Strip (d+1) :=
  ((Ball.one i).div (Ball.one j), Jet.const ((Ball.one 1).div (Ball.one j)) d)

def runX (d r i j : ℕ) :=
  jetCheck (d+1) (@horizontal _ (Jet.ops Ball.span (d+1)) r (interval d i j))

def runY (d m i j : ℕ) :=
  jetCheck (d+1) (@vertical _ (Jet.ops Ball.span (d+1)) m (interval d i j))

def xCheck (r : ℕ) :=
  if r = 3 ∨ 13 ≤ r then runX 2 r 1 96 && runX 2 r 3 96 else runX 2 r 1 48

def yCheck (m : ℕ) := runY 2 m 1 48

theorem interval_exact (t : ℝ) (d i j : ℕ) :
    Jet.captures Ball.Fits t (d+1) (interval d i j) ((i:ℝ)/j+t*(1/j)) :=
  Jet.cons ((Ball.one_fits i).divide (Ball.one_fits j) (fun _ => rfl))
    (Jet.exact_const Ball.closed.toSound
      ((show (Ball.one 1).Fits 1 by simpa using Ball.one_fits 1).divide (Ball.one_fits j)
        (fun _ => rfl)) t d)

theorem runX_valid {d r i j : ℕ} {t : ℝ} (h : |t| ≤ 1) (ok : runX d r i j = true) :
    Signs (lineX ((i:ℝ)/j+t*(1/j)) r) := by
  let _ : Arithmetic (Jet Ball (d+1)) := Jet.ops Ball.span (d+1)
  exact jet_valid h ((Jet.closed Ball.closed (Ball.span_fits h) (d+1)).toSound.horizontal
      (interval_exact t d i j) r) ok

theorem runY_valid {d m i j : ℕ} {t : ℝ} (h : |t| ≤ 1) (ok : runY d m i j = true) :
    Signs (lineY ((i:ℝ)/j+t*(1/j)) m) := by
  let _ : Arithmetic (Jet Ball (d+1)) := Jet.ops Ball.span (d+1)
  exact jet_valid h ((Jet.closed Ball.closed (Ball.span_fits h) (d+1)).toSound.vertical
      (interval_exact t d i j) m) ok

theorem lt24 {m : ℕ} (hm : 24 ≤ m) : 0 < reciprocal m ∧ reciprocal m ≤ 1/24 :=
  ⟨rec_pos (by omega),one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)⟩

theorem x_valid {m r : ℕ} (hm : 24 ≤ m) (hr : 3 ≤ r) (ok : xCheck r = true) :
    Signs (exactInputs m r) := by
  rw [← lineX_eq (by omega) hr]
  obtain ⟨x,y⟩ := lt24 hm
  unfold xCheck at ok
  split_ifs at ok
  · rw [Bool.and_eq_true] at ok
    rcases le_total (reciprocal m) (1/48) with u|u
    · convert runX_valid (t := 96*reciprocal m-1) (by rw [abs_le]; constructor <;> linarith)
        ok.1 using 2
      norm_num
      ring
    convert runX_valid (t := 96*reciprocal m-3) (by rw [abs_le]; constructor <;> linarith)
      ok.2 using 2
    norm_num
    ring
  convert runX_valid (t := 48*reciprocal m-1) (by rw [abs_le]; constructor <;> linarith)
    ok using 2
  norm_num
  ring

theorem y_valid {m r : ℕ} (hm : 2 ≤ m) (hr : 24 ≤ r) (ok : yCheck m = true) :
    Signs (exactInputs m r) := by
  rw [← lineY_eq hm (by omega)]
  obtain ⟨x,y⟩ := lt24 hr
  unfold yCheck at ok
  convert runY_valid (t := 48*reciprocal r-1) (by rw [abs_le]; constructor <;> linarith)
    ok using 2
  norm_num
  ring

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilLine

/- Erdos1020General/PencilFraction.lean -/
section FilePencilFraction
/-! Positive-denominator arithmetic with a zero denominator to propagate failed divisions. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

structure Frac where
  l : ℕ
  r : ℕ
  d : ℕ

namespace Frac

def num (v : ℕ) : Frac := ⟨v,0,1⟩
def add (a b : Frac) : Frac := ⟨a.l*b.d+a.d*b.l,a.r*b.d+a.d*b.r,a.d*b.d⟩
def neg (a : Frac) : Frac := ⟨a.r,a.l,a.d⟩
def sub (a b : Frac) : Frac := add a (neg b)
def mul (a b : Frac) : Frac := ⟨a.l*b.l+a.r*b.r,a.l*b.r+a.r*b.l,a.d*b.d⟩
def div (a b : Frac) : Frac :=
  ⟨a.l*b.d,a.r*b.d,if b.d = 0 then 0 else a.d*(b.l-b.r)⟩
def pos (a : Frac) : Bool := decide (0 < a.d ∧ a.r < a.l)

instance : Arithmetic Frac := ⟨num,add,sub,mul,div,neg,fun a => mul a a⟩

def Exact (a : Frac) (x : ℝ) : Prop := 0 < a.d → (a.d:ℝ)*x = (a.l:ℝ)-a.r

variable {a b : Frac} {x y : ℝ}

theorem exact_num (n : ℕ) : Exact (num n) (n:ℝ) := by simp [Exact,num]

theorem Exact.add (p : a.Exact x) (q : b.Exact y) : (a.add b).Exact (x+y) := by
  intro u
  have h := Nat.pos_of_mul_pos_right (show 0 < a.d*b.d from u)
  have k := Nat.pos_of_mul_pos_left (show 0 < a.d*b.d from u)
  simp only [Frac.add,Nat.cast_mul,Nat.cast_add]
  linear_combination (b.d:ℝ) * p h + (a.d:ℝ) * q k

theorem Exact.neg (p : a.Exact x) : a.neg.Exact (-x) := by
  intro u
  simp only [Frac.neg]
  linarith only [p u]

theorem Exact.sub (p : a.Exact x) (q : b.Exact y) : (a.sub b).Exact (x-y) := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

theorem Exact.mul (p : a.Exact x) (q : b.Exact y) : (a.mul b).Exact (x*y) := by
  intro u
  have h := Nat.pos_of_mul_pos_right (show 0 < a.d*b.d from u)
  have k := Nat.pos_of_mul_pos_left (show 0 < a.d*b.d from u)
  simp only [Frac.mul,Nat.cast_mul,Nat.cast_add]
  rw [mul_mul_mul_comm,p h,q k]
  ring

theorem Exact.div (p : a.Exact x) (q : b.Exact y) : (a.div b).Exact (x/y) := by
  intro u
  simp only [Frac.div] at u ⊢
  split_ifs at u ⊢ with h
  · exact False.elim (Nat.lt_irrefl _ u)
  have e := Nat.pos_of_mul_pos_right u
  have f := Nat.pos_of_mul_pos_left u
  have t := q (Nat.pos_of_ne_zero h)
  have w : b.r < b.l := by omega
  have z : 0 < (b.l:ℝ)-b.r := sub_pos.mpr (by exact_mod_cast w)
  have yy : y ≠ 0 := by
    intro hy
    rw [hy,mul_zero] at t
    exact z.ne' t.symm
  rw [Nat.cast_mul,Nat.cast_sub w.le,← t,Nat.cast_mul,Nat.cast_mul]
  field_simp
  linear_combination p e

theorem Exact.positive (p : a.Exact x) (t : a.pos = true) : 0 < x := by
  rw [pos,decide_eq_true_eq] at t
  have d : 0 < (a.d:ℝ) := by exact_mod_cast t.1
  apply pos_of_mul_pos_right _ d.le
  rw [p t.1]
  exact sub_pos.mpr (by exact_mod_cast t.2)

theorem sound : Sound Exact where
  number i := by rw [realNumber_eq]; exact exact_num i
  plus p q := p.add q
  minus p q := p.sub q
  times p q := p.mul q
  ratio p q := p.div q
  opposite p := p.neg
  square p := by rw [sq]; exact p.mul p

end Frac

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilFraction

/- Erdos1020General/PencilFixed.lean -/
section FilePencilFixed
/-! The point test uses a short integer recurrence for each binomial coefficient. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

def choose : ℕ → ℕ → ℕ
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => (n+1)*choose n k/(k+1)

theorem choose_eq (n k : ℕ) : choose n k = n.choose k := by
  induction k generalizing n with
  | zero => simp [choose]
  | succ k ih =>
    cases n with
    | zero => simp [choose]
    | succ n => rw [choose,ih,Nat.add_one_mul_choose_eq,Nat.mul_div_cancel _ (Nat.succ_pos k)]

namespace Frac

def invNat (n : ℕ) : Frac := ⟨1,0,n⟩
def select (n a b : ℕ) : Frac := ⟨choose (n-max a b) (min a b),0,choose n (min a b)⟩

def row (k r : ℕ) :=
  let d := select (k*r-1) (k-1) r
  let y := invNat r
  d.div ((num 1).sub ((d.mul y).div ((num 1).sub y)))

def grid (m r : ℕ) : Data Frac :=
  let b := row (m+1) r
  let B := row m r
  ⟨invNat m,invNat r,b,B,(B.sub b).mul ((num m).sub (invNat r))⟩

theorem scalar (i j : ℕ) : Exact ⟨i,0,j⟩ ((i:ℝ)/j) := by
  intro u
  change 0 < j at u
  simp only [Nat.cast_zero,sub_zero]
  exact mul_div_cancel₀ _ (by positivity)

theorem reciprocal_exact (n : ℕ) : (invNat n).Exact (reciprocal n) := by
  simpa only [invNat,reciprocal,Nat.cast_one] using scalar 1 n

theorem select_exact (n a b : ℕ) : (select n a b).Exact (smallerChoice n a b) := by
  simp only [select,choose_eq,smallerChoice]
  exact scalar _ _

theorem row_exact (k r : ℕ) : (row k r).Exact (point k r) := by
  have t : (num 1).Exact 1 := by simpa using exact_num 1
  have d := select_exact (k*r-1) (k-1) r
  have h := reciprocal_exact r
  exact d.div (t.sub ((d.mul h).div (t.sub h)))

theorem grid_exact (m r : ℕ) : Related Exact (grid m r) (form (fixed m r)) where
  x := reciprocal_exact _
  y := reciprocal_exact _
  b := row_exact _ _
  B := row_exact _ _
  change := ((row_exact m r).sub (row_exact (m+1) r)).mul ((exact_num m).sub (reciprocal_exact r))

def accepted (m r : ℕ) := check pos (grid m r)

theorem accepted_signs {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) (h : accepted m r = true) :
    Signs (exactInputs m r) := by
  rw [← fixed_eq hm hr]
  exact check_sound sound (fun _ _ a => a.positive) (grid_exact m r) h

set_option maxHeartbeats 1500000 in
theorem smallest : Signs (exactInputs 2 3) :=
  accepted_signs (by decide) (by decide) (by decide +kernel)

end Frac

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilFixed

/- Erdos1020General/PencilError.lean -/
section FilePencilError
/-! Four truncation errors for a short computation on the two-dimensional corner. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters Weights
noncomputable section
variable {m r : ℕ} {x : ℝ}

def smallError : ℝ := 1/2^31

theorem short_tails : tailL 8 ≤ smallError ∧ tailH 8 ≤ smallError ∧ tailG 5 ≤ smallError := by
  norm_num [tailL,tailH,q,tailG,smallError]

theorem short_exp (hx : |x| ≤ 2) : |Real.exp x - nest x 0 18| ≤ smallError := by
  rw [nest_exp]
  refine (exp_rough (n := 19) (by norm_num; linarith)).trans ?_
  unfold Parameters.term
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num [smallError,Nat.factorial]

theorem small_log (hm : 24 ≤ m) (hr : 24 ≤ r) : |logValue m r| ≤ 2 := by
  have h := restore_log hm (show 23 ≤ r by omega)
  have f := failure_pos (show 2 ≤ m+1 by omega) (show 2 ≤ r by omega)
  have a : 1 ≤ (r:ℝ)-1 := by
    have hr' : 24 ≤ (r:ℝ) := by exact_mod_cast hr
    linarith
  have b := inv_D_upper (show 1 ≤ m by omega) (show 2 ≤ r by omega)
  have c := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) a
  have u : 1/failure (m+1) r ≤ 4 := by linarith
  rw [div_le_iff₀ f] at u
  have d : 4 ≤ Real.exp 2 := by
    have p : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith
  have e := failure_le_weight (show 2 ≤ m+1 by omega) (show 2 ≤ r by omega)
  have v := up_nonneg (show 2 ≤ m+1 by omega) (show 2 ≤ r by omega)
  unfold upWeight at v
  rw [abs_le,← Real.exp_le_exp,← Real.exp_le_exp (x := logValue m r),h,Real.exp_neg]
  constructor
  · rw [← one_div,div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left d f.le]
  linarith

end

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilError

/- Erdos1020General/PencilSeries.lean -/
section FilePencilSeries
/-! Evaluate short power and geometric sums and the divided logarithm coefficients. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Finset
variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop}

section code
open scoped Arithmetic
open Arithmetic

def total (a : ℕ → α) : ℕ → α
  | 0 => 0
  | n+1 => total a n + a n

def power (a : α) : ℕ → α
  | 0 => 1
  | n+1 => power a n * a

def geometric (a : α) : ℕ → α
  | 0 => 0
  | n+1 => (1+geometric a n)/(1-a)

def faul (a : α) : ℕ → ℕ → α
  | 0, _ => 0
  | t+1, j =>
    (1-total (fun i => A.number (choose (j+1) i)*power a (j-i)*faul a t i) j) / (A.number j+1)

def coefficient (a : α) (j : ℕ) :=
  power (-1:α) (j+1+1)*faul a (j+2) (j+1)*geometric a (j+1)/(A.number j+1)

def initial (a : α) (n : ℕ) :=
  -total (fun i => power a i / (A.number i+1)) (n+1)

def horner (a : α) (f : ℕ → α) (k : ℕ) : ℕ → α
  | 0 => 0
  | n+1 => f k + a*horner a f (k+1) n

def nest (a : α) (i : ℕ) : ℕ → α
  | 0 => 1
  | n+1 => 1+a*nest a (i+1) n/(A.number i+1)

end code

namespace Sound

variable (s : Sound R) {a : α} {x : ℝ}
include s

theorem total {f : ℕ → α} {g : ℕ → ℝ} (n : ℕ) (h : ∀ i, i < n → R (f i) (g i)) :
    R (Calc.total f n) (∑ i ∈ range n, g i) := by
  induction n with
  | zero => rw [sum_range_zero]; exact s.number 0
  | succ n ih =>
    rw [sum_range_succ]
    exact s.plus (ih fun i hi => h i (by omega)) (h _ (by omega))

theorem power (p : R a x) (n : ℕ) : R (Calc.power a n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact s.one
  | succ n ih => rw [pow_succ]; exact s.times ih p

theorem geometric (p : R a x) (n : ℕ) : R (Calc.geometric a n) (Parameters.geo x n) := by
  induction n with
  | zero => exact s.number 0
  | succ n ih => exact s.ratio (s.plus s.one ih) (s.minus s.one p)

theorem faul (p : R a x) {t j : ℕ} (hj : j < t) :
    R (Calc.faul a t j) (Parameters.faul x j) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    rw [Calc.faul,Parameters.faul_eq]
    refine s.ratio (s.minus s.one (s.total j fun i hi => ?_)) (s.plus (s.num _) s.one)
    rw [choose_eq]
    exact s.times (s.times (s.num _) (s.power p _)) (ih (by omega))

theorem coefficient (p : R a x) (j : ℕ) :
    R (Calc.coefficient a j) (Parameters.coeff x j) :=
  s.ratio (s.times (s.times (s.power (s.opposite s.one) _)
    (s.faul p (show j+1 < j+2 by omega))) (s.geometric p _)) (s.plus (s.num _) s.one)

theorem initial (p : R a x) (n : ℕ) :
    R (Calc.initial a n) (-(∑ i ∈ range (n+1), x^i/((i:ℝ)+1))) :=
  s.opposite (s.total _ fun i _ => s.ratio (s.power p i) (s.plus (s.num i) s.one))

theorem horner (p : R a x) {f : ℕ → α} {g : ℕ → ℝ} (v : ∀ i, R (f i) (g i)) (k n : ℕ) :
    R (Calc.horner a f k n) (Parameters.horner x g k n) := by
  induction n generalizing k with
  | zero => exact s.number 0
  | succ n ih => exact s.plus (v k) (s.times p (ih (k+1)))

theorem nest (p : R a x) (i n : ℕ) : R (Calc.nest a i n) (Parameters.nest x i n) := by
  induction n generalizing i with
  | zero => exact s.one
  | succ n ih => exact s.plus s.one (s.ratio (s.times p (ih (i+1))) (s.plus (s.num i) s.one))

end Sound

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilSeries

/- Erdos1020General/PencilCorner.lean -/
section FilePencilCorner
/-! The two-variable program supplies both row weights and the scaled difference. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Finset Parameters
variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop}

section code
open scoped Arithmetic
open Arithmetic

def cornerProgram (x y b : α) (f : ℕ → α) (e : α) :=
  let L := b+x*Calc.horner x f 0 8+e
  let h := Calc.horner x (fun j => f j*geometric x (j+1)) 0 8+e
  let d := Calc.nest L 0 18+e
  let z := square x*h
  let g := Calc.nest z 1 4+e
  output x y d (d*(1+z*g)) (d*h*g)

end code

namespace Sound
variable (s : Sound R) {m r : ℕ} {a b c d : α} {f : ℕ → α}
include s

theorem correct {x z : ℝ} (p : R a x) (q : ∀ t, |t| ≤ smallError → R d t)
    (bnd : |z-x| ≤ smallError) : R (A.plus a d) z := by
  simpa only [add_sub_cancel] using s.plus p (q _ bnd)

theorem corner (hm : 24 ≤ m) (hr : 24 ≤ r) (p : R a (reciprocal m)) (q : R b (reciprocal r))
    (base : R c (-(∑ i ∈ range 9, (reciprocal r)^i/((i:ℝ)+1))))
    (coef : ∀ i, R (f i) (coeff (reciprocal r) i))
    (err : ∀ t, |t| ≤ smallError → R d t) :
    Related R (cornerProgram a b c f d) (form (exactInputs m r)) := by
  have hr' : 23 ≤ r := by omega
  have pl := s.plus base (s.times p (s.horner p coef 0 8))
  have ph := s.horner p (fun j => s.times (coef j) (s.geometric p (j+1))) 0 8
  have l := s.correct pl err (show |logValue m r - L (reciprocal m) (reciprocal r) 8| ≤
      smallError by rw [L_eq (by omega)]; exact (log_tail hm hr' 8).trans short_tails.1)
  have h := s.correct ph err (show |deltaLog m r - H (reciprocal m) (reciprocal r) 8| ≤
      smallError by rw [H_eq (by omega)]; exact (diff_tail hm hr' 8).trans short_tails.2.1)
  have v := s.correct (s.nest l 0 18) err (short_exp (small_log hm hr))
  rw [restore_log hm hr'] at v
  have z := s.times (s.square p) h
  obtain ⟨g,eg,eq⟩ := rel_residual (change_small hm hr').le 5
  have gn := s.nest z 1 4
  rw [nest_rel] at gn
  have gp := s.correct gn err (eg.trans short_tails.2.2)
  have D := s.times v (s.plus s.one (s.times z gp))
  have u : failure (m+1) r * (1+change m r*g) = failure m r := by
    rw [← eq,restore_change hm hr']
  unfold change at u
  rw [u] at D
  have exactD : failure m r - failure (m+1) r =
      (reciprocal m)^2*(failure (m+1) r*deltaLog m r*g) := by linarith only [u]
  have result := s.output p q v D (s.times (s.times v h) gp)
  rw [pack_eq (by omega) (by omega) exactD] at result
  exact result

end Sound

def Ball.haze : Ball := ⟨0,0,36893488147419103232,true⟩

theorem Ball.haze_fits (t : ℝ) (h : |t| ≤ smallError) : Ball.haze.Fits t := by
  intro _
  simp only [haze,center,Nat.cast_zero,sub_zero,abs_mul,scale]
  unfold smallError at h
  norm_num
  linarith

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilCorner

/- Erdos1020General/PencilRect.lean -/
section FilePencilRect
/-! Nest the verified univariate arithmetic in both coordinate directions. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

abbrev Rect (d e : ℕ) := Jet (Strip e) d

def outerUnit (e : ℕ) : Strip e := Jet.const Ball.span e

def xInterval (d e i j : ℕ) : Rect (d+1) e :=
  let _ : Arithmetic (Strip e) := Jet.ops Ball.span e
  (Jet.const ((Ball.one i).div (Ball.one j)) e,
    Jet.const (Jet.const ((Ball.one 1).div (Ball.one j)) e) d)

def rectData (d e i j k l : ℕ) : Data (Rect (d+1) (e+1)) :=
  let _ : Arithmetic (Strip (e+1)) := Jet.ops Ball.span (e+1)
  let _ : Arithmetic (Rect (d+1) (e+1)) := Jet.ops (outerUnit (e+1)) (d+1)
  let y := interval e k l
  let embed := fun a : Strip (e+1) => Jet.const a (d+1)
  cornerProgram (xInterval d (e+1) i j) (embed y) (embed (initial y 8))
    (fun z => embed (coefficient y z)) (embed (Jet.const Ball.haze (e+1)))

def collapse (d e : ℕ) (u : Rect d e) :=
  let _ : Arithmetic (Strip e) := Jet.ops Ball.span e
  Jet.eval Ball.span e (Jet.eval (outerUnit e) d u)

def runRect (d e i j k l : ℕ) :=
  let _ : Arithmetic (Strip (e+1)) := Jet.ops Ball.span (e+1)
  let _ : Arithmetic (Rect (d+1) (e+1)) := Jet.ops (outerUnit (e+1)) (d+1)
  check (fun a => (collapse (d+1) (e+1) a).pos) (rectData d e i j k l)

abbrev Covers (t v : ℝ) (d e : ℕ) :=
  Jet.captures (Jet.captures Ball.Fits v e) t d

theorem xInterval_exact {v : ℝ} (hv : |v| ≤ 1) (t : ℝ) (d e i j : ℕ) :
    Covers t v (d+1) e (xInterval d e i j) ((i:ℝ)/j+t*(1/j)) := by
  let _ : Arithmetic (Strip e) := Jet.ops Ball.span e
  have s := Jet.closed Ball.closed (Ball.span_fits hv) e
  refine Jet.cons (Jet.exact_const Ball.closed.toSound
    ((Ball.one_fits i).divide (Ball.one_fits j) (fun _ => rfl)) v e) ?_
  exact Jet.exact_const s.toSound (Jet.exact_const Ball.closed.toSound
    ((show (Ball.one 1).Fits 1 by simpa using Ball.one_fits 1).divide (Ball.one_fits j)
      (fun _ => rfl)) v e) t d

theorem collapse_exact {t v x : ℝ} {d e : ℕ} {a : Rect d e}
    (ht : |t| ≤ 1) (hv : |v| ≤ 1) (h : Covers t v d e a x) :
    (collapse d e a).Fits x := by
  let _ : Arithmetic (Strip e) := Jet.ops Ball.span e
  have s := Jet.closed Ball.closed (Ball.span_fits hv) e
  have f := Jet.exact_const Ball.closed.toSound (Ball.span_fits ht) v e
  exact Jet.exact_eval Ball.closed.toSound (Ball.span_fits hv) (Jet.exact_eval s.toSound f h)

theorem rect_valid {m r d e i j k l : ℕ} {t v : ℝ} (hm : 24 ≤ m) (hr : 24 ≤ r)
    (ht : |t| ≤ 1) (hv : |v| ≤ 1) (p : reciprocal m = (i:ℝ)/j+t*(1/j))
    (q : reciprocal r = (k:ℝ)/l+v*(1/l)) (ok : runRect d e i j k l = true) :
    Signs (exactInputs m r) := by
  let _ : Arithmetic (Strip (e+1)) := Jet.ops Ball.span (e+1)
  let _ : Arithmetic (Rect (d+1) (e+1)) := Jet.ops (outerUnit (e+1)) (d+1)
  have s := (Jet.closed Ball.closed (Ball.span_fits hv) (e+1))
  have a := (Jet.closed s (Jet.exact_const Ball.closed.toSound (Ball.span_fits ht) v (e+1))
    (d+1)).toSound
  have x := xInterval_exact hv t d (e+1) i j
  have y := interval_exact v e k l
  rw [← p] at x
  rw [← q] at y
  refine check_sound a (pos := fun a => (collapse (d+1) (e+1) a).pos)
    (fun _ _ w => (collapse_exact ht hv w).strict) (p := rectData d e i j k l) ?_ ok
  exact a.corner hm hr x (Jet.exact_const s.toSound y t (d+1))
    (Jet.exact_const s.toSound (s.toSound.initial y 8) t (d+1))
    (fun z => Jet.exact_const s.toSound (s.toSound.coefficient y z) t (d+1))
    (fun r hr => Jet.exact_const s.toSound
      (Jet.exact_const Ball.closed.toSound (Ball.haze_fits r hr) v (e+1)) t (d+1))

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilRect

/- Erdos1020General/PencilTile.lean -/
section FilePencilTile
/-! Run the two endpoint tests and the seven cubic signs separately to bound memory use. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

def part {α : Type} (p : List α) (idx : ℕ) :=
  if idx = 0 then p.take 12 else if idx = 1 then (p.drop 12).take 12 else p.drop 24

theorem total_check {α : Type} {p : List α} {f : α → Bool} (a : (part p 0).all f = true)
    (b : (part p 1).all f = true) (c : (part p 2).all f = true) : p.all f = true := by
  have t : part p 0 ++ (part p 1 ++ part p 2) = p := by
    change p.take 12 ++ ((p.drop 12).take 12 ++ p.drop (12+12)) = p
    rw [← List.drop_drop,List.take_append_drop,List.take_append_drop]
  rw [← t,List.all_append,List.all_append,a,b,c]
  rfl

def tile (i j k l idx : ℕ) :=
  let _ : Arithmetic (Strip 2) := Jet.ops Ball.span 2
  let _ : Arithmetic (Rect 2 2) := Jet.ops (outerUnit 2) 2
  let p := program (rectData 1 1 i j k l)
  (part p idx).all fun a => (collapse 2 2 a).pos

theorem join_tile {i j k l : ℕ} (a : tile i j k l 0 = true)
    (b : tile i j k l 1 = true) (c : tile i j k l 2 = true) :
    runRect 1 1 i j k l = true := by
  let _ : Arithmetic (Strip 2) := Jet.ops Ball.span 2
  let _ : Arithmetic (Rect 2 2) := Jet.ops (outerUnit 2) 2
  exact total_check (p := program (rectData 1 1 i j k l))
    (f := fun a => (collapse 2 2 a).pos) a b c

def inside (x : ℝ) (i j : ℕ) : Prop := |j*x-i| ≤ 1

theorem adjustment (x : ℝ) {j : ℕ} (hj : 0 < j) (i : ℕ) :
    x = (i:ℝ)/j+(j*x-i)*(1/j) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast hj
  field_simp
  ring

theorem on_tile {m r i j k l : ℕ} (hm : 24 ≤ m) (hr : 24 ≤ r)
    (ok : runRect 1 1 i j k l = true) (hj : 0 < j) (hl : 0 < l)
    (p : inside (reciprocal m) i j) (q : inside (reciprocal r) k l) :
    Signs (exactInputs m r) :=
  rect_valid hm hr p q (adjustment _ hj _) (adjustment _ hl _) ok

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilTile

/- Erdos1020General/PencilRectangle.lean -/
section FilePencilRectangle
/-! The seven arithmetic tests suffice, including reciprocal values on subdivision boundaries. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

theorem geometric_cover
    (checked0 : runRect 1 1 1 384 1 192 = true)
    (checked1 : runRect 1 1 3 384 1 192 = true)
    (checked2 : runRect 1 1 1 192 3 192 = true)
    (checked3 : runRect 1 1 1 192 3 96 = true)
    (checked4 : runRect 1 1 3 192 1 48 = true)
    (checked5 : runRect 1 1 3 96 1 96 = true)
    (checked6 : runRect 1 1 3 96 3 96 = true)
    {m r : ℕ} (hm : 24 ≤ m) (hr : 24 ≤ r) :
    Signs (exactInputs m r) := by
  obtain ⟨x₀,x₁⟩ := lt24 hm
  obtain ⟨y₀,y₁⟩ := lt24 hr
  rcases le_total (reciprocal m) (1/96) with a|a
  · rcases le_total (reciprocal r) (1/48) with b|b
    · rcases le_total (reciprocal r) (1/96) with c|c
      · rcases le_total (reciprocal m) (1/192) with d|d
        · apply on_tile hm hr checked0 (by decide) (by decide) <;>
            norm_num [inside,abs_le] <;> constructor <;> linarith
        apply on_tile hm hr checked1 (by decide) (by decide) <;>
          norm_num [inside,abs_le] <;> constructor <;> linarith
      apply on_tile hm hr checked2 (by decide) (by decide) <;>
        norm_num [inside,abs_le] <;> constructor <;> linarith
    apply on_tile hm hr checked3 (by decide) (by decide) <;>
      norm_num [inside,abs_le] <;> constructor <;> linarith
  rcases le_total (reciprocal m) (1/48) with b|b
  · apply on_tile hm hr checked4 (by decide) (by decide) <;>
      norm_num [inside,abs_le] <;> constructor <;> linarith
  rcases le_total (reciprocal r) (1/48) with c|c
  · apply on_tile hm hr checked5 (by decide) (by decide) <;>
      norm_num [inside,abs_le] <;> constructor <;> linarith
  apply on_tile hm hr checked6 (by decide) (by decide) <;>
    norm_num [inside,abs_le] <;> constructor <;> linarith

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilRectangle
