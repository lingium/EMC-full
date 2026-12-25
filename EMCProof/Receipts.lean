module

public import EMCProof.Organize
public import Vendor.Erdos1020General.Group47SymbolTurn

@[expose] public section

open Finset Erdos1020 Erdos1020.Slice Erdos1020.Slice.Traces
open Erdos1020.Slice.Traces.Moments Erdos1020.Domains Erdos1020.Symbolic
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse

abbrev Receipt := Word × ℕ

def receipts (s k : ℕ) (z : Region) : List Receipt :=
  ((products (s+1) z).map sorted).zip (fees (s+1) k z)

def ordered (a : List Receipt) :=
  Sequence.sort a (fun u v => decide (u.1 ≤ v.1))

def Covers (f : Key → ℝ) (xs : List Receipt) :=
  ∀ t ∈ xs, |evalWord f t.1| ≤ (t.2:ℝ)

variable {s k : ℕ} {z : Region} {f : Key → ℝ}

theorem bound (h : BoundedRows s k z (cells s z f)) : Covers f (receipts s k z) := by
  rintro ⟨w,v⟩ e
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp e
  simp only [receipts,List.getElem?_zip_eq_some,List.getElem?_map] at hj
  have hn := (checked (s+1) k z).unpack.1
  rw [← decoded,List.length_map] at hn
  cases a : (products (s+1) z)[j]? with
  | none => simp [a] at hj
  | some b =>
    cases c : (fees (s+1) k z)[j]? with
    | none => simp [c] at hj
    | some d =>
      simp [a,c] at hj
      obtain ⟨rfl,rfl⟩ := hj
      have hlt : j < width z := by rw [← hn]; exact (List.getElem?_eq_some_iff.mp a).choose
      have g := h.cap ⟨j,hlt⟩
      simp only [cells,coordinate,majorant,feeAt,← at_decode,wordAt,a,c,
        Option.getD_some] at g
      rw [eval_sorted]
      simpa only [evalWord,decode,List.map_map,Function.comp_def] using g

theorem ordered_bound {l : List Receipt} (c : Covers f l) : Covers f (ordered l) := by
  intro i hi
  exact c i ((Sequence.sort_perm _ _).mem_iff.mp hi)

end EMCProof.Sparse
