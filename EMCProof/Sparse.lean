module

public import Vendor.Erdos1020General.Group46TapeOut11

@[expose] public section

/-!
Sparse moment arithmetic, keeping the scalar expressions shared until after the moment expansion.
The proof uses the sparse sum, product and substitution lemmas from the Hjulskov library.
-/
namespace EMCProof.Sparse
open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
open Erdos1020.Slice.Traces.Moments.Code Erdos1020.Symbolic
abbrev Expr := Term Unit
abbrev Row := Terms Word Expr
abbrev Data := Option Row

def mul : Expr → Expr → Expr
  | .one, y => y
  | x, .one => x
  | x, y => .mul x y

def rules : Rules Word Expr where
  le x y := decide (x ≤ y)
  add := .add
  zero _ := false
  join x y := sorted (x ++ y)
  times := mul
  opposite := .neg

def power (a : Row) : ℕ → Row
  | 0 => [([], .one)]
  | j+1 => rules.product (power a j) a

def inv : Row → Data
  | [] => some []
  | [([],x)] => some [([],.div .one x)]
  | _ => none

def pair (r : Row → Row → Row) (a b : Data) : Data := a.bind fun x => b.map (r x)

def ops : Tape.Ops Data where
  input i := some [([i],.one)]
  arg i := some [([],.arg i)]
  zero := some []
  one := some [([],.one)]
  nat i := some [([],.nat i)]
  add := pair rules.sum
  sub x y := pair rules.sum x (y.map rules.minus)
  mul := pair rules.product
  div x y := pair rules.product x (y.bind inv)
  neg x := x.map rules.minus
  pow x n := x.map fun r => power r n

noncomputable section
variable (s : Scalar → ℝ) (f : Key → ℝ)

def count (x : Expr) := Code.value s (fun _ => 0) x

def evaluate (t : Row) := val (evalWord f) (count s) t

theorem correct : rules.Correct (evalWord f) (count s) where
  add _ _ := rfl
  zero _ h := by contradiction
  join i j := by
    change evalWord f (sorted (i++j)) = _
    rw [eval_sorted]
    simp [evalWord]
  times x y := by
    change count s (mul x y) = _
    cases x <;> cases y <;> simp [mul,count,Code.value]
  opposite _ := rfl

theorem times (a b : Row) :
    evaluate s f (rules.product a b) = evaluate s f a * evaluate s f b :=
  (correct s f).product a b

theorem plus (a b : Row) :
    evaluate s f (rules.sum a b) = evaluate s f a + evaluate s f b :=
  (correct s f).toCorrect.sum _ a b

theorem opposite (a : Row) :
    evaluate s f (rules.minus a) = -evaluate s f a := (correct s f).minus a

theorem powers (a : Row) (n : ℕ) :
    evaluate s f (power a n) = evaluate s f a ^ n := by
  induction n with
  | zero => simp [power,evaluate,count,Code.value,evalWord]
  | succ n ih => rw [power,times,ih,pow_succ]

theorem invert (a b : Row) (e : inv a = some b) :
    evaluate s f b = (evaluate s f a)⁻¹ := by
  unfold inv at e
  split at e
  · cases e
    simp [evaluate]
  · cases e
    simp [evaluate,count,Code.value,evalWord]
  contradiction

def Represents (a : Data) (v : ℝ) := ∀ x, a = some x → evaluate s f x = v

variable {s f} {a b : Data} {x y : ℝ}

theorem unary (ha : Represents s f a x) (g : Row → Row) (h : ℝ → ℝ)
    (rel : ∀ r, evaluate s f (g r) = h (evaluate s f r)) :
    Represents s f (a.map g) (h x) := by
  intro r hr
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [rel,ha v hv]

theorem binary (ha : Represents s f a x) (hb : Represents s f b y)
    (g : Row → Row → Row) (h : ℝ → ℝ → ℝ)
    (rel : ∀ r t, evaluate s f (g r t) = h (evaluate s f r) (evaluate s f t)) :
    Represents s f (pair g a b) (h x y) := by
  intro r hr
  obtain ⟨v,hv,ht⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp ht
  rw [rel,ha v hv,hb w hw]

theorem invert_rep (ha : Represents s f a x) : Represents s f (a.bind inv) x⁻¹ := by
  intro r hr
  obtain ⟨v,hv,ht⟩ := Option.bind_eq_some_iff.mp hr
  rw [invert s f _ _ ht, ha v hv]

theorem sound (s : Scalar → ℝ) (f : Key → ℝ) : Tape.Sound ops (Represents s f) s f where
  input i := by simp [ops,Represents,evaluate,count,Code.value,evalWord]
  arg i := by simp [ops,Represents,evaluate,count,Code.value,evalWord]
  zero := by simp [ops,Represents,evaluate]
  one := by simp [ops,Represents,evaluate,count,Code.value,evalWord]
  nat i := by simp [ops,Represents,evaluate,count,Code.value,evalWord]
  add a b := binary a b _ (·+·) (plus s f)
  sub a b := by
    rw [sub_eq_add_neg]
    exact binary a (unary b _ Neg.neg (opposite s f)) _ (·+·) (plus s f)
  mul a b := binary a b _ (·*·) (times s f)
  div a b := by
    rw [div_eq_mul_inv]
    exact binary a (invert_rep b) _ (·*·) (times s f)
  neg a := unary a _ Neg.neg (opposite s f)
  pow n a := unary a (fun r => power r n) (·^n) (fun r => powers s f r n)
end

def col (k : ℕ) (z : Region) (i : ℕ) : Data := some [(wordAt k z i,.one)]

def table (m r : ℕ) (z : Region) :=
  Tape.matrix ops (col (m+1) z) m r z

theorem col_correct (s : Scalar → ℝ) (m : ℕ) (z : Region) (f : Key → ℝ) (i : ℕ) :
    Represents s f (col (m+1) z i) (coordinate m z f i) := by
  intro x e
  simp only [col, Option.some.injEq] at e
  subst x
  simp only [evaluate,val_cons,val_nil,add_zero,count,Code.value,mul_one]
  rw [coordinate,← at_decode]
  simp [evalWord,decode,Function.comp_def]

theorem rows (m r : ℕ) (z : Region) (f : Key → ℝ) :
    List.Forall₂ (Represents (numeric (Wire.source m r) (Wire.area m r) z) f)
      (table m r z) (program m r z f) :=
  Tape.matrix_ok (sound _ f) (col_correct _ m z f)

end EMCProof.Sparse
