module

public import EMCProof.Jet.Prepared

@[expose] public section

open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet.Alphabet
abbrev Cells (α : Type) := List (List (ℕ × α))

def commonRow {α : Type} (r : List (ℕ × α)) :=
  r.filter (fun a => decide (a.1 < 2062))

def common {α : Type} (t : Cells α) :=
  (t.map commonRow).filter (fun l => !l.isEmpty)
def change {α β : Type} (f : α → β) (t : Cells α) :=
  t.map (fun l => l.map (fun a => (a.1,f a.2)))

theorem through {α β : Type} (f : α → β) (t : Cells α) :
    common (change f t) = change f (common t) := by
  have shift (r : List (ℕ × α)) :
      commonRow (r.map (fun a => (a.1,f a.2))) = (commonRow r).map (fun a => (a.1,f a.2)) := by
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [commonRow,List.map_cons,List.filter_cons] at ih ⊢
      rw [ih]
      split <;> rfl
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [common,change,List.map_cons,List.filter_cons,shift,List.isEmpty_map] at ih ⊢
    split <;> simp only [List.map_cons,ih]

set_option maxRecDepth 64000
set_option maxHeartbeats 120000000

theorem unmarked :
    common ((Sparse.selected true).map Prod.snd) = (Sparse.selected false).map Prod.snd := by
  code_refl

theorem derive {m n : Table} (upper : matchesRows m (Sparse.selected true))
    (eq : common m = n) : matchesRows n (Sparse.selected false) := by
  let f := fun t : Sparse.Expr => EMCProof.Normal.finish (EMCProof.Normal.rewrite t)
  let g := fun p : Pair => some p.source
  unfold matchesRows left at upper ⊢
  have law : change g m = change f ((Sparse.selected true).map Prod.snd) := by
    simpa only [change,List.map_map,Function.comp_def,f,g,reference] using upper
  have h := congrArg common law
  rw [through,through,eq,unmarked] at h
  simpa only [change,List.map_map,Function.comp_def,f,g,reference] using h

end EMCProof.Jet.Alphabet
