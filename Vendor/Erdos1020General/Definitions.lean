module

/-
Copyright 2026 The Formal Conjectures Authors (definitions excerpted at 9097e2f90e66).
Licensed under the Apache License, Version 2.0.
-/
/- Adapted for Lean modules. The unused rank-four interface is omitted. -/
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Matching and extremal number definitions from Google DeepMind's Formal Conjectures,
commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, via Hjulskov v2.0.0. -/

namespace Finset
variable {V : Type*} [DecidableEq V]

def HasHypergraphMatching (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ M ⊆ H, M.card = k ∧ (M : Set (Finset V)).Pairwise Disjoint

end Finset

namespace Hypergraph

open scoped Classical in
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

end Hypergraph

namespace Erdos1020

noncomputable def f (n r k : ℕ) : ℕ :=
  Hypergraph.extremalNumber n r fun H ↦ ¬ H.HasHypergraphMatching k

/-- Conjectured extremal value in the Erdős Matching Conjecture for `n ≥ r * k - 1`. -/
def emcBound (n r k : ℕ) : ℕ :=
  max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

/-- Exact statement of Erdős Problem #1020 at matching size `k` and rank `r`. -/
def EMCStatement (r k : ℕ) : Prop :=
  ∀ n : ℕ, r * k - 1 ≤ n → f n r k = emcBound n r k

end Erdos1020
