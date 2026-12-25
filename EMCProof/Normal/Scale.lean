module

public import EMCProof.Sparse
public import Vendor.Erdos1020General.Group40SymbolScalars

@[expose] public section

/-!
Separate the powers of x=1/m, y=1/r by a single pass quotient an expression.
The rational factors that remain use the same syntax in every region.
-/
open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Normal

inductive Atom where
  | x | y | b | B | bt | Bt | gap | diff
  deriving Inhabited, DecidableEq, Repr
abbrev Form := Term Atom
structure Env where
  atom : Atom → ℝ
  arg : Scalar → ℝ
  hx : atom .x ≠ 0
  hy : atom .y ≠ 0

noncomputable def Env.read (e : Env) (a : Form) := Code.value e.arg e.atom a
structure Part where
  x : ℤ
  y : ℤ
  body : Form

namespace Part
def push (i : Atom) (n : ℕ) (a : Form) : Form :=
  if n = 0 then a else if n = 1 then .mul (.atom i) a else .mul (.pow (.atom i) n) a
def lower (a : Part) (i j : ℤ) :=
  push .x (a.x-i).toNat (push .y (a.y-j).toNat a.body)
def plus (a b : Part) : Part :=
  let i := min a.x b.x
  let j := min a.y b.y
  ⟨i,j,.add (a.lower i j) (b.lower i j)⟩
def minus (a : Part) : Part := ⟨a.x,a.y,.neg a.body⟩
def times (a b : Part) : Part := ⟨a.x+b.x,a.y+b.y,.mul a.body b.body⟩
def quotient (a b : Part) : Part := ⟨a.x-b.x,a.y-b.y,.div a.body b.body⟩
def plain (f : Form) : Part := ⟨0,0,f⟩
def raise (a : Part) : ℕ → Part
  | 0 => plain .one
  | n+1 => (raise a n).times a
noncomputable def val (e : Env) (a : Part) :=
  e.atom .x^a.x * e.atom .y^a.y * e.read a.body

variable (e : Env)
theorem push_val (i : Atom) (n : ℕ) (a : Form) :
    e.read (push i n a) = e.atom i ^ n * e.read a := by
  unfold push
  split
  · subst n; simp
  split
  · subst n; simp [Env.read,Code.value]
  rfl

theorem lower_val {a : Part} {i j : ℤ} (p : i ≤ a.x) (q : j ≤ a.y) :
    e.atom .x^i * e.atom .y^j * e.read (a.lower i j) = val e a := by
  have r {x : ℝ} (h : x ≠ 0) {i j : ℤ} (p : i ≤ j) : x^i * x^(j-i).toNat = x^j := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),← zpow_add₀ h,show i+(j-i)=j by omega]
  rw [lower,push_val,push_val,val]
  conv_rhs => rw [← r e.hx p,← r e.hy q]
  ring

theorem plus_val (a b : Part) : val e (a.plus b) = val e a + val e b := by
  let i := min a.x b.x
  let j := min a.y b.y
  change e.atom .x^i * e.atom .y^j * (e.read (a.lower i j) + e.read (b.lower i j)) = _
  rw [mul_add,lower_val e (min_le_left _ _) (min_le_left _ _),
    lower_val e (min_le_right _ _) (min_le_right _ _)]

theorem minus_val (a : Part) : val e a.minus = -val e a := by
  simp [minus,val,Env.read,Code.value]
theorem times_val (a b : Part) : val e (a.times b) = val e a * val e b := by
  simp only [times,val,Env.read,Code.value,zpow_add₀ e.hx,zpow_add₀ e.hy]
  ring
theorem quotient_val (a b : Part) : val e (a.quotient b) = val e a / val e b := by
  simp only [quotient,val,Env.read,Code.value,zpow_sub₀ e.hx,zpow_sub₀ e.hy,div_eq_mul_inv,
    mul_inv_rev]
  ring
theorem plain_val (a : Form) : val e (plain a) = e.read a := by simp [val,plain]
theorem raise_val (a : Part) (n : ℕ) : val e (a.raise n) = val e a ^ n := by
  induction n with
  | zero => rw [raise,plain_val,pow_zero]; rfl
  | succ n ih => rw [raise,times_val,ih,pow_succ]

theorem via (a : Part) (v : ℝ) (h : val e a = v) :
    e.read a.body = e.atom .x^(-a.x) * e.atom .y^(-a.y) * v := by
  rw [← h,val,zpow_neg,zpow_neg]
  have p := zpow_ne_zero a.x e.hx
  have q := zpow_ne_zero a.y e.hy
  field_simp

end Part
open EMCProof.Normal.Part

def core : Code.Field → Part
  | .m => ⟨-1,0,.one⟩
  | .r => ⟨0,-1,.one⟩
  | .b => plain (.atom .b)
  | .B => plain (.atom .B)
  | .bt => plain (.atom .bt)
  | .Bt => plain (.atom .Bt)
def primitive : Term Code.Field → Part
  | .atom a => core a
  | .arg _ | .zero => plain .zero
  | .one => plain .one
  | .nat n => plain (.nat n)
  | .add a b => (primitive a).plus (primitive b)
  | .sub a b => (primitive a).plus (primitive b).minus
  | .mul a b => (primitive a).times (primitive b)
  | .div a b => (primitive a).quotient (primitive b)
  | .neg a => (primitive a).minus
  | .pow a k => (primitive a).raise k

theorem primitive_ok (e : Env) (s : Wire.Vars)
    (h : ∀ i, val e (core i) = Code.Field.atVars s i) (t : Term Code.Field) :
    val e (primitive t) = interpret s t := by
  unfold interpret
  induction t <;> simp only [primitive,h,plus_val,minus_val,times_val,quotient_val,raise_val,plain_val,
    Code.value,sub_eq_add_neg] <;> first | rfl | simp_all

def orderX : Scalar → ℤ
  | .name .m | .name .N => -1
  | .name .rho | .name .lo => 1
  | .name .hi => 2
  | .prob _ _ n => n
  | _ => 0
def orderY : Scalar → ℤ
  | .name .r | .name .N | .rank _ => -1
  | _ => 0

def normalized (a : Wire.Area) (z : Region) (i : Scalar) : Form :=
  (primitive (Symbolic.argument a z i)).lower (orderX i) (orderY i)
def term (i : Scalar) : Part := ⟨orderX i,orderY i,.arg i⟩

def addCase (u v : Sparse.Expr) (a b : Part) : Part :=
  match u,v with
  | .arg (.name .B),.neg (.arg (.name .b)) => ⟨1,0,.atom .gap⟩
  | .arg (.name .D),.neg (.arg (.name .Dm)) => ⟨1,0,.atom .diff⟩
  | _,_ => a.plus b

def rewrite : Sparse.Expr → Part
  | .arg i => term i
  | .atom _ | .zero => plain .zero
  | .one => plain .one
  | .nat n => plain (.nat n)
  | .add a b => addCase a b (rewrite a) (rewrite b)
  | .sub a b => (rewrite a).plus (rewrite b).minus
  | .mul a b => (rewrite a).times (rewrite b)
  | .div a b => (rewrite a).quotient (rewrite b)
  | .neg a => (rewrite a).minus
  | .pow a k => (rewrite a).raise k

structure Laws (e : Env) (v : Scalar → ℝ) : Prop where
  regular : ∀ i, val e (term i) = v i
  gap : e.atom .x * e.atom .gap = v (.name .B) - v (.name .b)
  diff : e.atom .x * e.atom .diff = v (.name .D) - v (.name .Dm)

theorem rewrite_ok {e : Env} {v : Scalar → ℝ} (h : Laws e v) (t : Sparse.Expr) :
    val e (rewrite t) = Sparse.count v t := by
  unfold Sparse.count
  induction t with
  | arg i => exact h.regular i
  | atom | zero | one | nat => rw [rewrite,plain_val]; rfl
  | add a b ih jh =>
    rw [rewrite]
    unfold addCase
    split
    · simpa only [val,Env.read,Code.value,zpow_one,zpow_zero,mul_one,sub_eq_add_neg] using h.gap
    · simpa only [val,Env.read,Code.value,zpow_one,zpow_zero,mul_one,sub_eq_add_neg] using h.diff
    · rw [plus_val,ih,jh]; rfl
  | sub a b ih jh => rw [rewrite,plus_val,minus_val,ih,jh,Code.value,sub_eq_add_neg]
  | mul a b ih jh => rw [rewrite,times_val,ih,jh]; rfl
  | div a b ih jh => rw [rewrite,quotient_val,ih,jh]; rfl
  | neg a ih => rw [rewrite,minus_val,ih]; rfl
  | pow a k ih => rw [rewrite,raise_val,ih]; rfl
end EMCProof.Normal
