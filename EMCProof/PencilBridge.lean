module

public import EMCProof.Insertion
public import EMCProof.Exterior
public import EMCProof.Eight
public import Vendor.Erdos1020General.Group37PencilConnect
public import EMCProof.Table
public import EMCProof.Clear
public import Vendor.Adapted.Far09SectionInfinity
public import Vendor.Adapted.Far17SectionReviewed
public import Vendor.Erdos1020General.Group38CapsProgram

@[expose] public section

/-!
A common interface for the two-layer induction and verified rows from the finite matching library.
This module does not use a premise asserting successful execution of an external verifier.
-/
open Finset EMC Erdos1020 Erdos1020.Slice Erdos1020.Slice.Traces
open Erdos1020.Slice.Traces.Moments Erdos1020.Domains
noncomputable section
namespace EMCProof
variable {n s k : ℕ} {G : Family n} {H : Row n → ℝ}

theorem Candidate.upper (h : Candidate s k G H) :
    energy s k G H < 11/10 * (coordinates (s+1) k G H).vStar :=
  Pencil.below_high (initial h.centres h.rank h.population) h.obstruction.toOnLine h.previous.rows

theorem Candidate.word_bound {n s k : ℕ} {G : Family n} {H : Row n → ℝ}
    (h : Candidate s k G H) :
    ∃ z : Region, Fast.Active s z ∧ ∃ f : Key → ℝ, BoundedRows s k z (cells s z f) := by
  have hn := h.population
  subst n
  obtain ⟨z,skipped,hz⟩ := h.window.short
  have ne : z ≠ .high := by
    rintro rfl
    exact h.upper.not_ge hz.2.2.1
  obtain ⟨u,hu,_,_⟩ := realize h.centres h.rank rfl h.previous h.obstruction hz
    (Pencil.Calc.Caps.checked s h.rank z)
  have e : cells s z (Key.value u) = assignment u z := rfl
  have far : z = .far → s < 8 := by
    rintro rfl
    by_contra n
    by_cases big : 16 ≤ s
    · exact Ordered.Sections.far_large big hu
    have review : Ordered.Sections.Reviewed s k := by
      unfold Ordered.Sections.Reviewed
      omega
    exact Ordered.Sections.far_reviewed review hu
  have wide : z = .medium → 24 ≤ s := by intro v;have := skipped v;omega
  refine ⟨z,⟨ne,wide,far⟩,Key.value u,?_⟩
  rw [e]
  exact ⟨(special u z).1,hu.floor,absolute hu.toMeets,Code.laws h.centres h.rank z u hu⟩

end EMCProof
