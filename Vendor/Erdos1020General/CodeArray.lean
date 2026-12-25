module

public import Vendor.Erdos1020General.Group35CodeShelf

@[expose] public section

/-! Adapted from Rasmus Hjulskov v2.0.0 (MIT, see Vendor/README.md).
Keep the coefficient and row proofs. The separate verification of the high-variance
region is needed at the combinatorial step only. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

open Certificate

/-- This matrix is fixed before a certificate or a family is specified. -/
def coefficients (m r : ℕ) (z : Region) : ArrayAt m z :=
  fun i j =>
    Poly.coefficient (order (m+1) z) ((archive m r z)[i.val]?.getD []) j.val

theorem exact_rows (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    Matches m r z (coefficients m r z) := by
  intro f i x hx
  rw [← archive_eval,List.getElem?_map] at hx
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hx
  have t := (List.getElem?_eq_some_iff.mp hp).choose
  rw [archive_length hm hr] at t
  have v := archive_listed m r z p (List.mem_of_getElem? hp)
  rw [zero_add,readAt,dite_eq_left t,scores]
  simp only [coefficients,hp,Option.getD_some]
  exact v.eval (checked (m+1) r z).unpack.1 f

theorem certified (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    ArithmeticAgreement m r z (coefficients m r z) :=
  (exact_rows hm hr z).agreement hm hr

theorem laws (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    RowLaws m r z (coefficients m r z) := (certified hm hr z).formula.laws

end Erdos1020.Slice.Traces.Moments.Code
