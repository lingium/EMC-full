module

public import EMCProof.Table

@[expose] public section

/-! Transpose the sparse expansion once. No information about the numerical factors
or even the sorting order is needed for the equality. -/
open Erdos1020 Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Symbolic
namespace EMCProof.Sparse

abbrev Positions := List (ℕ × Expr)
abbrev Columns := Terms Word Positions

def addition : AddRules Word Positions where
  le a b := decide (a ≤ b)
  add := List.append
  zero _ := false

def label (u : Row × ℕ) : Columns :=
  u.1.map fun t => (t.1, [(u.2,t.2)])

def transpose : ℕ → List (Row × ℕ) → Columns
  | _, [] => []
  | _, [x] => label x
  | 0, l => l.flatMap label
  | n+1, l =>
    let m := l.length/2
    addition.sum (transpose n (l.take m)) (transpose n (l.drop m))

noncomputable section

def contribution (s : Scalar → ℝ) (w : ℕ → ℝ) (l : Positions) :=
  (l.map fun t => w t.1 * count s t.2).sum

def total (s : Scalar → ℝ) (f : Key → ℝ) (w : ℕ → ℝ) (l : Columns) :=
  val (evalWord f) (contribution s w) l

variable (s : Scalar → ℝ) (f : Key → ℝ) (w : ℕ → ℝ)

theorem total_add (a b : Columns) :
    total s f w (addition.sum a b) = total s f w a + total s f w b := by
  have q : addition.Correct (contribution s w) := by
    constructor
    · intro u v
      simp [addition,contribution]
    · intro u h; contradiction
  exact q.sum (evalWord f) a b

theorem single (x : Row × ℕ) :
    total s f w (label x) = w x.2 * evaluate s f x.1 := by
  rcases x with ⟨r,n⟩
  unfold total label evaluate
  simp only [val,List.map_map,Function.comp_def,contribution,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  induction r with
  | nil => simp
  | cons e r ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]; ring

theorem flat (l : List (Row × ℕ)) : total s f w (l.flatMap label) =
    (l.map fun x => w x.2 * evaluate s f x.1).sum := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,← single,← ih]
    exact val_append _ _ _ _

theorem transpose_ok (n : ℕ) (l : List (Row × ℕ)) :
    total s f w (transpose n l) = (l.map fun x => w x.2 * evaluate s f x.1).sum := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [transpose,total]
    | cons x t =>
      cases t with
      | nil => simpa [transpose] using single s f w x
      | cons y r => exact flat s f w _
  | succ n ih =>
    cases l with
    | nil => simp [transpose,total]
    | cons x t =>
      cases t with
      | nil => simpa [transpose] using single s f w x
      | cons y r =>
        rw [transpose, total_add, ih, ih, ← List.sum_append, ← List.map_append,
          List.take_append_drop] <;> simp

theorem combine (x y : List Row) (i : ℕ) (A B : Columns)
    (a : total s f w A = ((x.zipIdx i).map fun t => w t.2 * evaluate s f t.1).sum)
    (b : total s f w B = ((y.zipIdx (i+x.length)).map fun t => w t.2 * evaluate s f t.1).sum) :
    total s f w (addition.sum A B) =
      (((x++y).zipIdx i).map fun t => w t.2 * evaluate s f t.1).sum := by
  rw [total_add,a,b,List.zipIdx_append,List.map_append,List.sum_append]
end
end EMCProof.Sparse
