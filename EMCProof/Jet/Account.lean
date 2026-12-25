module

public import EMCProof.Jet.Inputs
public import EMCProof.Jet.Gram
public import EMCProof.CommonBounds

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Symbolic
open Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
open EMCProof.Normal

def scalar (d : Degree) (u : Atom → Box) (v : Scalar → Box) (q : Sparse.Expr) :=
  match finish (Normal.rewrite q) with
  | none => (⟨0,0,0,1⟩ : Box)
  | some x => eval d u v x

noncomputable def column (d : Degree) (u : Atom → Box) (v : Scalar → Box) (p : Factors Box) :
    Sparse.Positions → Box
  | [] => ⟨0,0,0,0⟩
  | (i,q)::l => (raw (squareSlot p (Fast.refs i)) (scalar d u v q)).add (column d u v p l)

def charge (d : Degree) (w : Word) (b : ℕ) (a : Box) : Box.Cost :=
  if w.isEmpty then ⟨a.mass,gain d true a.pos a.neg,a.bad+a.mass/H⟩
  else ⟨b*a.mass,b*gain d false a.pos a.neg,a.bad+a.mass/H⟩

noncomputable def account (d : Degree) (u : Atom → Box) (v : Scalar → Box) (p : Factors Box) :
    List Sparse.Receipt → Sparse.Columns → Box.Cost
  | (w,b)::a,(_,l)::xs => (charge d w b (column d u v p l)).plus (account d u v p a xs)
  | _,_ => ⟨0,0,0⟩

variable {t : At} {u : Atom → Box} {v : Scalar → Box}
  {s k : ℕ} {z : Region} {hs : 2 ≤ s} {hk : 3 ≤ k}
  {p : Factors Box} {r : Factors ℝ} {f : Key → ℝ}

theorem scalar_ok (h : InputOk t u v (env s k z hs hk)) (q : Sparse.Expr) :
    encloses t (scalar t.d u v q) (Sparse.count (Sparse.coefficientsAt s k z) q) := by
  intro ok
  unfold scalar at *
  split at ok
  · contradiction
  · rename_i a e
    have j := regularized hs hk z _ _ e (h.valid a ok)
    rw [← j]
    exact h.correct a ok

theorem column_ok (h : InputOk t u v (env s k z hs hk)) (g : Encoded t p r)
    (l : Sparse.Positions) :
    Has t t.d.twice (column t.d u v p l) ((S:ℝ)*Sparse.contribution
      (Sparse.coefficientsAt s k z) (fun i => number r (Fast.refs i)) l) := by
  induction l with
  | nil => simpa [column,Sparse.contribution] using Has.literal t t.d.twice 0
  | cons a l ih =>
    rcases a with ⟨i,q⟩
    simp only [column,Sparse.contribution,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    rw [mul_left_comm (S:ℝ)]
    exact ((g.slot _).raw (scalar_ok h q)).plus ih

theorem charge_ok {l : Degree} {a : Box} {x : ℝ} {b : ℕ} {w : Word}
    (fit : Suitable t.d) (h : Has t l a ((S:ℝ)*x)) (g : |evalWord f w| ≤ (b:ℝ)) :
    (charge t.d w b a).bounds S (evalWord f w * x) := by
  unfold charge
  split
  · rename_i empty
    have : w = [] := List.isEmpty_iff.mp empty
    subst w
    intro test
    obtain ⟨i,j⟩ := Nat.add_eq_zero_iff.mp test
    have k := h.sign fit i ((Nat.div_eq_zero_iff_lt (by decide : 0 < H)).mp j) true
    simpa only [ite_true,evalWord,List.map_nil,List.prod_nil,one_mul] using k
  · intro test
    obtain ⟨i,j⟩ := Nat.add_eq_zero_iff.mp test
    have k := h.sign fit i ((Nat.div_eq_zero_iff_lt (by decide : 0 < H)).mp j) false
    simp only [Bool.false_eq_true,ite_false] at k
    have le := mul_le_mul g (le_sub_iff_add_le.mpr k) (abs_nonneg _) (Nat.cast_nonneg _)
    have a₁ := le_abs_self (evalWord f w*((S:ℝ)*x))
    rw [abs_mul] at a₁
    simp only [Nat.cast_mul]
    linarith only [le,a₁]

theorem account_ok (h : InputOk t u v (env s k z hs hk)) (g : Encoded t p r)
    (a : List Sparse.Receipt) (b : Sparse.Columns) (c : Sparse.Covers f a)
    (w : a.map Prod.fst = b.map Prod.fst) :
    (account t.d u v p a b).bounds S (Sparse.total (Sparse.coefficientsAt s k z)
      f (fun i => number r (Fast.refs i)) b) := by
  induction a generalizing b with
  | nil => simp at w; simp [w,Box.Cost.bounds,Sparse.total,account]
  | cons y a ih =>
    rcases y with ⟨t,q⟩
    cases b with
    | nil => simp at w
    | cons x b =>
      rcases x with ⟨j,l⟩
      simp only [List.map_cons,List.cons.injEq] at w
      obtain ⟨rfl,w⟩ := w
      have one := charge_ok h.fit (column_ok h g l) (c (t,q) List.mem_cons_self)
      have two := ih b (fun i hi => c _ (List.mem_cons_of_mem _ hi)) w
      unfold Sparse.total at *
      rw [account,val_cons]
      exact one.plus two

end EMCProof.Jet
