module

public import EMCProof.Jet.Enclose
public import EMCProof.Structure

@[expose] public section

/-! Real polynomial multipliers. The equalities may have arbitrary weights.
All other weights are the lower triangle of a matrix of scalar products. -/
open Finset Erdos1020 Erdos1020.Domains Erdos1020.Slice.Certificate
open Erdos1020.Slice.Traces.Moments
namespace EMCProof.Jet
open Fast

structure Factors (α : Type) where
  free : ℕ → α
  rows : ℕ → ℕ → α
  zeroTail : ℕ → ℕ → Bool

def dot (v : Factors Box) (i j : ℕ) : ℕ → Box
  | 0 => ⟨0,0,0,0⟩
  | n+1 => (dot v i j n).add (raw (v.rows i n) (v.rows j n))

/-- Each test uses a shift of the left input row. The omitted products all have
a zero left factor. Checking only a few lengths limits the size of the proof term. -/
def choosePrefix (b : Bool) (x y : Box) := if b then x else y

def shorten (v : Factors Box) (i j n q : ℕ) (rest : Box) : Box :=
  if q < n then choosePrefix (v.zeroTail i q) (dot v i j q) rest else rest

def trimmed (v : Factors Box) (i j n : ℕ) : Box :=
  shorten v i j n 2 <| shorten v i j n 5 <| shorten v i j n 8 <|
  shorten v i j n 12 <| shorten v i j n 16 (dot v i j n)

def squareSlot (v : Factors Box) (a : Slot) :=
  if a.dim = 0 then v.free a.left
  else (trimmed v a.left a.right a.dim).scale a.mult

noncomputable section
def number (v : Factors ℝ) (a : Slot) : ℝ :=
  if a.dim = 0 then v.free a.left
  else a.mult * ∑ k ∈ range a.dim, v.rows a.left k * v.rows a.right k

def Encoded (t : At) (v : Factors Box) (w : Factors ℝ) : Prop :=
  (∀ i, Has t t.d (v.free i) (w.free i)) ∧
  (∀ i k, Has t t.d.half (v.rows i k) (w.rows i k)) ∧
  (∀ k, w.rows 0 k = 0) ∧
  (∀ i q, v.zeroTail i q = true → ∀ k, q ≤ k → w.rows i k = 0)

variable {t : At} {v : Factors Box} {w : Factors ℝ}

theorem Encoded.dot (h : Encoded t v w) (i j n : ℕ) :
    Has t t.d (Jet.dot v i j n) (∑ k ∈ range n, w.rows i k*w.rows j k) := by
  induction n with
  | zero => simpa [Jet.dot] using Has.literal t t.d 0
  | succ n ih =>
    rw [Jet.dot,sum_range_succ]
    exact ih.plus ((h.2.1 _ _).half (h.2.1 _ _))

theorem Encoded.shorten (h : Encoded t v w) (i j n q : ℕ) {a : Box}
    (b : Has t t.d a (∑ k ∈ range n, w.rows i k*w.rows j k)) :
    Has t t.d (Jet.shorten v i j n q a) (∑ k ∈ range n, w.rows i k*w.rows j k) := by
  unfold Jet.shorten choosePrefix
  split
  · rename_i lt
    split
    · rename_i hz
      have e : (∑ k ∈ range q, w.rows i k*w.rows j k) =
          ∑ k ∈ range n, w.rows i k*w.rows j k := by
        refine sum_subset (range_mono lt.le) ?_
        intro k _ outside
        rw [h.2.2.2 i q hz k (not_lt.mp (mt mem_range.mpr outside)),zero_mul]
      rw [← e]
      exact h.dot i j q
    exact b
  exact b

theorem Encoded.trimmed (h : Encoded t v w) (i j n : ℕ) :
    Has t t.d (Jet.trimmed v i j n) (∑ k ∈ range n, w.rows i k*w.rows j k) :=
  h.shorten i j n 2 <| h.shorten i j n 5 <| h.shorten i j n 8 <|
  h.shorten i j n 12 <| h.shorten i j n 16 (h.dot i j n)

theorem Encoded.slot (h : Encoded t v w) (a : Slot) :
    Has t t.d (squareSlot v a) (number w a) := by
  unfold squareSlot number
  split
  · exact h.1 _
  exact (h.trimmed _ _ _).scale _

theorem okBlock {a : Fast.Plan} {o d : ℕ} (h : verifyBlock a o d = true) (v : Factors ℝ) :
    ∃ R, Represents (fun i => number v (a i)) o d R := by
  refine ⟨fun i k : Fin d => v.rows (row a o i.val) k.val,?_⟩
  intro i j le
  have ne : 0 < d := Nat.zero_lt_of_lt i.isLt
  have e := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i.val (mem_range.mpr i.isLt))
      j.val (mem_range.mpr (Nat.lt_succ_of_le le)))
  rw [matrix.lower _ _ _ _ _ le]
  change number v (a (o+(tri i.val+j.val))) = _
  rw [e,number,triangular,gram]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => v.rows (row a o i.val) k * v.rows (row a o j.val) k) d]
  rcases le.eq_or_lt with rfl|lt
  · simp [ne.ne']
  · have u : j.val < i.val := lt
    simp [ne.ne',lt,u]

theorem okAll {a : Fast.Plan} {o : ℕ} {ds : List ℕ} (h : verify a o ds = true) (v : Factors ℝ) :
    Factored (fun i => number v (a i)) o ds := by
  induction ds generalizing o with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨okBlock l v,ih r⟩

theorem realign (s : ℕ) (z : Region) (v : Factors ℝ) :
    Sparse.permute (marked z) (Sparse.shrink s z
      (fun i => number v (original refs (hasBounds s) (marked z) i))) =
      (fun i => number v (refs i)) := by
  funext i
  let j := orderIndex (marked z) i
  have u : original refs (hasBounds s) (marked z)
      (if j < Fast.width (marked z) then j else j + Sparse.widthExtra s) = refs i := by
    rw [show Sparse.widthExtra s = padding (hasBounds s) from (padding_eq s).symm,unpad]
    unfold j
    rw [inverse_order]
  rw [← u]
  dsimp only [Sparse.permute,Sparse.shrink,Sparse.cut,Fast.width,j,orderIndex]
  split_ifs <;> rfl

theorem Encoded.expected (e : Encoded t v w) {s k : ℕ} {z : Region} {f : Key → ℝ}
    (hs : 2 ≤ s) (hk : 3 ≤ k) (h : BoundedRows s k z (cells s z f)) :
    0 ≤ Sparse.total (Sparse.coefficientsAt s k z) f (fun i => number w (refs i))
      (Sparse.selected (marked z)) := by
  let u i := number w (original refs (hasBounds s) (marked z) i)
  have hw : Factored u 6 (shapes (s+1) z) := by
    rw [← sizes_eq]
    exact okAll (consistent _ _) w
  have hu : Sparse.Unused s z u := by
    intro j hj
    have b : j < padding (hasBounds s) := by rw [padding_eq]; exact hj
    change number w (original refs (hasBounds s) (marked z) (width (marked z)+j)) = 0
    rw [original]
    simp only [ite_eq_left (show width (marked z) ≤ width (marked z)+j ∧
      width (marked z)+j < Fast.width (marked z)+padding (hasBounds s) by omega)]
    simp [number,Fast.blank,e.2.2.1]
  rw [← realign s z, Sparse.collated (marked z) _ _ _,Sparse.reindex]
  exact Sparse.pruned hs hk h u hw hu
end
end EMCProof.Jet
