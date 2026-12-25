module

public import EMCProof.Jet.Alphabet
public import EMCProof.Jet.Machine

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Symbolic
open Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet.Alphabet
open EMCProof.Normal

abbrev Row := List (ℕ × Pair)
abbrev Table := List Row

def left (x : Row) := x.map fun t => (t.1, some t.2.source)
def reference (l : Sparse.Positions) := l.map fun t => (t.1,finish (Normal.rewrite t.2))

noncomputable def total (d : Degree) (u : Atom → Box) (v : Scalar → Box) (p : Factors Box) :
    Row → Offset.Values
  | [] => ⟨0,0,0,0,0⟩
  | (i,q)::xs => (Offset.pay d (Offset.weight d p (Fast.refs i)) (eval d u v q.target)).plus
      (total d u v p xs)

noncomputable def calculate (d : Degree) (u : Atom → Box) (v : Scalar → Box) (p : Factors Box) :
    List Sparse.Receipt → Table → Box.Cost
  | (w,b)::a,l::xs => (Offset.charge d w b l.length (total d u v p l)).plus
      (calculate d u v p a xs)
  | _,_ => ⟨0,0,0⟩

theorem saves (d : Degree) (u : Atom → Box) (v : Scalar → Box) (p : Factors Box)
    (x : Row) (y : Sparse.Positions) (e : left x = reference y) :
    total d u v p x = Offset.sum d u v p y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons => simp [left,reference] at e
  | cons a x ih =>
    cases y with
    | nil => simp [left,reference] at e
    | cons b y =>
      obtain ⟨i,q⟩ := a
      obtain ⟨j,g⟩ := b
      simp only [left,reference,List.map_cons,List.cons.injEq,Prod.mk.injEq] at e
      obtain ⟨⟨rfl,h⟩,m⟩ := e
      rw [total,Offset.sum,ih _ m,← q.same,scalar,← h]

def matchesRows (x : Table) (y : Sparse.Columns) :=
  x.map left = y.map (fun t => reference t.2)

theorem charges (d : Degree) (u : Atom → Box) (v : Scalar → Box) (p : Factors Box)
    (a : List Sparse.Receipt) (x : Table) (y : Sparse.Columns) (e : matchesRows x y) :
    calculate d u v p a x = Offset.account d u v p a y := by
  induction a generalizing x y with
  | nil => rfl
  | cons t a ih =>
    cases y with
    | nil =>
      cases x with
      | nil => rfl
      | cons => simp [matchesRows] at e
    | cons b y =>
      cases x with
      | nil => simp [matchesRows] at e
      | cons r x =>
        obtain ⟨w,s⟩ := t
        obtain ⟨k,z⟩ := b
        simp only [matchesRows,List.map_cons,List.cons.injEq] at e
        have h := congrArg List.length e.1
        simp only [left,reference,List.length_map] at h
        rw [calculate,Offset.account,saves _ _ _ _ _ _ e.1,h,ih _ _ e.2]

theorem exact {a : Rates} {y : Sparse.Columns} {f : Engine} (x : Table) (e : matchesRows x y)
    (m : ∀ c d u v p, f c d u v p = calculate d u v p (a c) x) : Exact a y f := by
  intro c d u v p
  rw [m,charges _ _ _ _ _ _ _ e]

end EMCProof.Jet.Alphabet
