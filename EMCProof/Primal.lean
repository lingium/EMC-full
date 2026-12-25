module

public import EMCProof.Program

@[expose] public section

open Finset Erdos1020 Erdos1020.Slice Erdos1020.Slice.Traces
open Erdos1020.Slice.Traces.Moments Erdos1020.Domains
open Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Slice.Certificate

namespace EMCProof.Sparse
noncomputable section

noncomputable def front (b : Bool) :=
  expandedEqRows ++ expandedBaseRows ++ if b then expandedTraceRows else []

noncomputable def back (b : Bool) := expandedBaseData ++ if b then expandedTraceData else []

noncomputable def data (b : Bool) := front b ++ back b

theorem front_size (b : Bool) : (front b).length = (if b then 234 else 16) := by
  cases b <;> decide +kernel

def cut (z : Region) := if marked z then 234 else 16

def widthExtra (s : ℕ) := if s+1 ≤ 4 then 0 else 130

theorem width_limits (s k : ℕ) (z : Region) : (limits s k z).length = widthExtra s := by
  simp only [limits,List.length_map,Tape.supplement,widthExtra]
  split
  · rfl
  generalize eq : priority (marked z) = xs
  have hs : xs.length = 65 := eq ▸ priority_size _
  suffices ∀ l : List ℕ, (l.flatMap (fun i =>
      let q := ((fees (s+1) k z)[i]?.getD 0)
      [ops.sub (ops.nat q) (col (s+1) z i), ops.add (ops.nat q) (col (s+1) z i)])).length =
      2*l.length by rw [this,hs]
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 2 + 2*l.length = 2*(l.length+1)
    omega

def sumOn (w : ℕ → ℝ) (v : Row → ℝ) (i : ℕ) (a : List Row) :=
  ((a.zipIdx i).map fun t => w t.2 * v t.1).sum

theorem concat (w : ℕ → ℝ) (v : Row → ℝ) (i : ℕ) (a b : List Row) :
    sumOn w v i (a++b) = sumOn w v i a + sumOn w v (i+a.length) b := by
  simp only [sumOn,List.zipIdx_append,List.map_append,List.sum_append]

theorem substitute (v : Row → ℝ) {w w' : ℕ → ℝ} (i j : ℕ) (a : List Row)
    (eq : ∀ k < a.length, w (i+k) = w' (j+k)) :
    sumOn w v i a = sumOn w' v j a := by
  induction a generalizing i j with
  | nil => simp [sumOn]
  | cons x xs ih =>
    have a : w i = w' j := by simpa using eq 0 (by simp)
    have b := ih (i+1) (j+1) (by
      intro k hk
      rw [add_assoc,add_assoc,add_comm 1]
      exact eq _ (by simp; omega))
    simp only [sumOn,List.zipIdx_cons,List.map_cons,List.sum_cons,a] at b ⊢
    rw [b]

def shrink (s : ℕ) (z : Region) (w : ℕ → ℝ) (i : ℕ) :=
  if i < cut z then w i else w (i+widthExtra s)

def Unused (s : ℕ) (z : Region) (w : ℕ → ℝ) :=
  ∀ j < widthExtra s, w (cut z+j) = 0

theorem remove (s k : ℕ) (z : Region) (w : ℕ → ℝ) (v : Row → ℝ) (hu : Unused s z w) :
    sumOn w v 0 (plan s k z) = sumOn (shrink s z w) v 0 (data (marked z)) := by
  have h : plan s k z = front (marked z) ++ (limits s k z ++ back (marked z)) := by
    simp only [plan,front,back,List.append_assoc]
  have size : (front (marked z)).length = cut z := front_size _
  have first := substitute v (w := w) (w' := shrink s z w) 0 0 (front (marked z))
    (by intro i hi; rw [size] at hi; simp [shrink,hi])
  have last := substitute v (w := w) (w' := shrink s z w) (cut z + widthExtra s)
      (cut z) (back (marked z)) (by
    intro i _
    unfold shrink
    rw [ite_eq_right (by omega)]
    congr 1
    omega)
  have middle := substitute v (w := w) (w' := fun _ => 0) (cut z) 0 (limits s k z)
    (by intro j hj; rw [width_limits] at hj; exact hu j hj)
  have zero : sumOn (fun _ => 0) v 0 (limits s k z) = 0 := by simp [sumOn]
  rw [h,data,concat,concat _ v 0 (front _),concat,size,zero_add,width_limits,
    first,last,middle,zero,zero_add]

theorem pruned {s k : ℕ} {z : Region} {f : Key → ℝ}
    (hs : 2 ≤ s) (hk : 3 ≤ k) (hv : BoundedRows s k z (cells s z f))
    (w : ℕ → ℝ) (hw : Factored w 6 (shapes (s+1) z)) (hu : Unused s z w) :
    0 ≤ sumOn (shrink s z w) (evaluate (coefficientsAt s k z) f) 0 (data (marked z)) := by
  rw [← remove s k z w _ hu]
  exact weighted hs hk hv w hw
end

end EMCProof.Sparse
