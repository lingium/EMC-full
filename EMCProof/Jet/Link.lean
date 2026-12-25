module

public import EMCProof.Jet.Peel

@[expose] public section

/-! Check a normalized coefficient once. The unmarked column array is the
restriction of the marked one to the first 2,062 rows with empty columns removed. -/
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet.Alphabet

theorem concat {x y : Table} {p q r : Sparse.Columns}
    (a : matchesRows x p) (b : matchesRows y q) (eq : r = p ++ q) :
    matchesRows (x ++ y) r := by
  simp only [matchesRows] at a b ⊢
  rw [eq,List.map_append,List.map_append,a,b]

def Compiled (a : Rates) (l : Table) (m : Engine) : Prop :=
  ∀ c d u v p, m c d u v p = calculate d u v p (a c) l

theorem join {l₁ l₂ : List Sparse.Receipt} {cs₁ cs₂ : Table}
    (h : l₁.length = cs₁.length) (d : Degree) (u : EMCProof.Normal.Atom → Box)
    (v : Scalar → Box) (p : Factors Box) :
    calculate d u v p (l₁++l₂) (cs₁++cs₂) =
    (calculate d u v p l₁ cs₁).plus (calculate d u v p l₂ cs₂) := by
  induction l₁ generalizing cs₁ with
  | nil =>
    have he : cs₁ = [] := List.length_eq_zero_iff.mp h.symm
    subst cs₁
    simp [calculate,Box.Cost.plus]
  | cons x t ih =>
    cases cs₁ with
    | nil => simp at h
    | cons y r =>
      obtain ⟨w,b⟩ := x
      have m := Nat.succ.inj h
      rw [List.cons_append,List.cons_append,calculate,calculate,ih m]
      simp only [Box.Cost.plus,Nat.add_assoc]

theorem chain {l₀ l₁ l₂ : Rates} {cs₁ cs₂ : Table}
    {g h : Engine} (left : Compiled l₁ cs₁ g) (right : Compiled l₂ cs₂ h)
    (hl : ∀ c, l₀ c = l₁ c ++ l₂ c)
    (length : ∀ c, (l₁ c).length = cs₁.length) :
    Compiled l₀ (cs₁++cs₂) (together g h) := by
  intro c d u v p
  rw [together,left,right,hl c,join (length c)]

end EMCProof.Jet.Alphabet
