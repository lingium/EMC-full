module

public import EMCProof.Jet.Prices
public import EMCProof.Normal.Factors

@[expose] public section

/-! Sound evaluation via the reciprocal coordinates. A zero divisor cannot be
used to certify an identity that relies on cancellation. -/
open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
open EMCProof.Normal

variable {t : At} {a b : Box} {x y : ℝ}
theorem nonzero (e : Suitable t.d) (h : encloses t a x) (g : Has t t.d b y)
    (ok : (accept t.d a b).bad = 0) : x ≠ 0 := by
  let r := err a b
  let q := uncertainty t.d r
  change r.bad + r.mass/H + 2*q/(S*S) = 0 at ok
  obtain ⟨u,v⟩ := Nat.add_eq_zero_iff.mp ok
  obtain ⟨i,j⟩ := Nat.add_eq_zero_iff.mp u
  have c := (Nat.div_eq_zero_iff_lt (by decide : 0 < H)).mp j
  have p := (Nat.div_eq_zero_iff_lt (Nat.mul_pos scalePos scalePos)).mp v
  have s : Has t t.d.twice ⟨0,S*S,S*S,0⟩ (-((S:ℝ)*S)) := by
    simpa only [Nat.cast_mul,Box.flip] using (Has.literal t t.d.twice (S*S)).flip
  have l : Has t t.d.twice r ((S:ℝ)*x*y+ -(S*S:ℝ)) := (Has.raw h g).plus s
  have er : |(S:ℝ)*x*y+ -(S*S:ℝ)| ≤ (q:ℝ) := Has.abs e l i c
  rintro rfl
  rw [mul_zero,zero_mul,zero_add,abs_neg,abs_of_nonneg (by positivity)] at er
  have r' : (2:ℝ)*q < (S:ℝ)*S := by exact_mod_cast p
  linarith only [er,r',Nat.cast_nonneg (α := ℝ) q]

def power (d : Degree) (a : Box) : ℕ → Box
  | 0 => Box.exact S 1
  | n+1 => mul d (power d a n) a
def eval (d : Degree) (u : Atom → Box) (v : Scalar → Box) : Form → Box
  | .atom i => u i
  | .arg i => v i
  | .zero => Box.exact S 0
  | .one => Box.exact S 1
  | .nat n => Box.exact S n
  | .add a b => (eval d u v a).add (eval d u v b)
  | .sub a b => (eval d u v a).add (eval d u v b).flip
  | .mul a b => mul d (eval d u v a) (eval d u v b)
  | .div a b => ratio d (eval d u v a) (eval d u v b)
  | .neg a => (eval d u v a).flip
  | .pow a k => power d (eval d u v a) k

theorem pow_ok (fit : Suitable t.d) (h : encloses t a x) (n : ℕ) :
    encloses t (power t.d a n) (x^n) := by
  induction n with
  | zero => rw [power,pow_zero]; simpa using encloses.const t 1
  | succ n ih => rw [power,pow_succ]; exact encloses.mul fit ih h

variable {e : Env} {u : Atom → Box} {v : Scalar → Box}
structure InputOk (t : At) (u : Atom → Box) (v : Scalar → Box) (e : Env) : Prop where
  fit : Suitable t.d
  atom : ∀ i, encloses t (u i) (e.atom i)
  arg : ∀ i, encloses t (v i) (e.arg i)

theorem InputOk.correct (h : InputOk t u v e) (f : Form) :
    encloses t (eval t.d u v f) (e.read f) := by
  unfold Env.read
  induction f with
  | atom i => exact h.atom _
  | arg i => exact h.arg _
  | zero => simpa [eval,Code.value] using encloses.const t 0
  | one => simpa [eval,Code.value] using encloses.const t 1
  | nat n => exact encloses.const t _
  | add a b i j => exact i.plus j
  | sub a b i j => rw [Code.value,sub_eq_add_neg]; exact i.plus j.flip
  | mul a b i j => exact encloses.mul h.fit i j
  | div a b i j => exact encloses.ratio h.fit i j
  | neg a i => exact i.flip
  | pow a n i => exact pow_ok h.fit i n

theorem parts {d : Degree} (r : (mul d a b).bad = 0) : a.bad = 0 ∧ b.bad = 0 :=
  Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp r).1
theorem div_parts {d : Degree} (r : (ratio d a b).bad = 0) :
    a.bad = 0 ∧ b.bad = 0 ∧ (inv d b).bad = 0 := by
  obtain ⟨i,j⟩ := parts r
  refine ⟨i,?_,j⟩
  exact (Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp
    (Nat.add_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp j).1).1).1).1

theorem power_good {n : ℕ} {d : Degree} (h : (power d a n).bad = 0) (hn : n ≠ 0) :
    a.bad = 0 := by
  cases n
  · contradiction
  case succ n =>
    rw [power] at h
    exact (parts h).2

theorem InputOk.valid (h : InputOk t u v e) (f : Form)
    (r : (eval t.d u v f).bad = 0) : Valid e f := by
  induction f with
  | atom | arg | zero | one | nat => trivial
  | add a b i j | sub a b i j =>
    obtain ⟨c,d⟩ := Nat.add_eq_zero_iff.mp r
    exact ⟨i c,j d⟩
  | mul a b i j =>
    obtain ⟨c,d⟩ := parts r
    exact ⟨i c,j d⟩
  | div a b i j =>
    obtain ⟨c,d,tz⟩ := div_parts r
    let q := guess t.d (eval t.d u v b)
    exact ⟨i c,j d,nonzero h.fit (h.correct b) (load_ok h.fit t.d q.pos q.neg) tz⟩
  | neg a i => exact i r
  | pow a n i =>
    cases n with
    | zero => trivial
    | succ n => exact i (power_good r (Nat.succ_ne_zero _))
end EMCProof.Jet
