module

public import EMCProof.Reduction

@[expose] public section

/-! Compare both insertions into the same short row, including the unused part of its weight. -/
open Finset EMC Erdos1020 Erdos1020.Slice Erdos1020.Slice.Traces
noncomputable section
namespace EMCProof
variable {n k s : ℕ} {G : Family n} {H : Row n → ℝ}
    {i j : Fin n} {B : Row n}

theorem complement_order {f : Row n → ℝ} (hk : 1 ≤ k) (dec : ShiftMono k f)
    (h : i < j) (hi : i ∉ B) (hj : j ∉ B) :
    K k univ f (insert i B) ≤ K k univ f (insert j B) := by
  let V : Row n := univ \ insert i (insert j B)
  have a : i ∉ V := by simp [V]
  have b : j ∉ V := by simp [V]
  have e : univ \ insert i B = insert j V := by
    ext x
    by_cases hx : x = j
    · simp [hx,h.ne',hj]
    simp [V,hx]
  have e' : univ \ insert j B = insert i V := by
    ext x
    by_cases hx : x = i
    · simp [hx,h.ne,hi]
    simp [V,hx]
  rw [K,K,e,e',avg_insert V _ b k hk, avg_insert V _ a k hk]
  apply add_le_add_left
  refine mul_le_mul_of_nonneg_left (avg_mono ?_) (by positivity)
  intro X hx
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hx
  apply dec i j h
  refine mem_powersetCard.mpr ⟨fun x hX => ?_,size⟩
  have no := (mem_sdiff.mp (sub hX)).2
  exact mem_sdiff.mpr ⟨mem_univ _,fun e => no (by
    simp only [mem_insert,mem_singleton] at e ⊢
    tauto)⟩

def LeftOn (u : Fin n → ℝ) (B : Row n) :=
  ∀ i j, i < j → i ∉ B → j ∉ B → u j ≤ u i

def result (s k : ℕ) (G : Family n) (H : Row n → ℝ) (B : Row n) (i : Fin n) :=
  (ind G (insert i B) - H B) * slack s k G H (insert i B)

namespace Candidate
variable (h : Candidate s k G H)
include h

theorem mono_slack (lt : i < j) (hi : i ∉ B) (hj : j ∉ B) :
    slack s k G H (insert j B) ≤ slack s k G H (insert i B) := by
  have hs := h.centres
  have hk : 2 ≤ k := le_trans (by decide) h.rank
  have p := h.obstruction.toPair
  have d : ShiftMono k (upperTest s k G H) := by
    intro u v hv X hx
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((decreasing_ind p.shifted).mono k _ _ hv X hx) (up_nonneg hs hk))
      (mul_le_mul_of_nonneg_left (p.dec.lift hk _ _ hv X hx) (low_pos hs hk).le)
  have hn := (off_size hs hk h.population).2.1
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (complement_order (by omega) d lt hi hj) _)
    (mul_nonneg (rate_pos hk hn).le (low_pos (by omega) hk).le)

theorem inserted_le (B : Row n) (hi : i ∉ B) : H B ≤ ind G (insert i B) := by
  classical
  by_cases a : 0 < H B
  · have hit := (mem_filter.mp (h.obstruction.support B a)).2.1 i hi
    simpa [ind,hit] using (h.obstruction.range B).2
  exact le_trans (not_lt.mp a) (ind_range _ _).1

theorem result_nonneg (hi : i ∉ B) : 0 ≤ result s k G H B i := by
  have hi0 := h.inserted_le B hi
  by_cases good : insert i B ∈ G
  · exact mul_nonneg (sub_nonneg.mpr hi0) (h.obstruction.toPair.localizes h.centres
      (le_trans (by decide) h.rank) h.population h.previous.rows _ good).1
  have e : ind G (insert i B) = H B :=
    le_antisymm (by simpa [ind,good] using (h.obstruction.range B).1) hi0
  rw [result,e,sub_self,zero_mul]

theorem mono_result (B : Row n) : LeftOn (result s k G H B) B := by
  intro i j lt hi hj
  have m := (decreasing_ind h.obstruction.shifted).compare lt hi hj
  have g := h.inserted_le B hj
  by_cases a : insert j B ∈ G
  · have l := h.obstruction.toPair.localizes h.centres (le_trans (by decide) h.rank)
      h.population h.previous.rows _ a
    exact mul_le_mul (sub_le_sub m le_rfl) (h.mono_slack lt hi hj)
      l.1 (sub_nonneg.mpr (h.inserted_le B hi))
  have e : ind G (insert j B) = H B :=
    le_antisymm (by simpa [ind,a] using (h.obstruction.range B).1) g
  have z : result s k G H B j = 0 := by rw [result,e,sub_self,zero_mul]
  exact z.le.trans (h.result_nonneg hi)

omit h in
theorem compare {u z : Fin n → ℝ} (hu : LeftOn u B) (hz : Antitone z)
    (hi : i ∉ B) (hj : j ∉ B) : 0 ≤ (z i-z j)*(u i-u j) := by
  rcases lt_trichotomy i j with a | rfl | a
  · exact mul_nonneg (sub_nonneg.mpr (hz a.le)) (sub_nonneg.mpr (hu i j a hi hj))
  · simp
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hz a.le)) (sub_nonpos.mpr (hu j i a hj hi))

def interaction (k : ℕ) (z : Fin n → ℝ) (v : Row n → Fin n → ℝ)
    (q : Row n → Fin n → Fin n → ℝ) :=
  avg (space (k-1) (Fin n)) fun B =>
    avg Bᶜ fun i => avg Bᶜ fun j => (z i-z j)*(v B i-v B j)*q B i j

theorem interaction_nonneg (v : Row n → Fin n → ℝ) (hv : ∀ B, LeftOn (v B) B)
    (q : Row n → Fin n → Fin n → ℝ) (hq : ∀ B i j, 0 ≤ q B i j) :
    0 ≤ interaction k (label s k G H) v q := by
  have p := initial h.centres h.rank h.population
  refine Draw.nonneg_average _ fun B _ => Draw.nonneg_average _ fun i hi =>
    Draw.nonneg_average _ fun j hj => ?_
  exact mul_nonneg (compare (hv B) (p.ordered h.obstruction.toPair)
    (mem_compl.mp hi) (mem_compl.mp hj)) (hq B i j)

theorem inserted_square (q : Row n → Fin n → Fin n → ℝ) :
    0 ≤ interaction k (label s k G H) (fun B i => ind G (insert i B)) (fun B i j => q B i j ^ 2) ∧
    0 ≤ interaction k (label s k G H) (result s k G H) (fun B i j => q B i j ^ 2) := by
  constructor
  · refine h.interaction_nonneg (fun B i => ind G (insert i B)) ?_
      (fun B i j => q B i j ^ 2) (fun _ _ _ => sq_nonneg _)
    intro B i j lt hi hj
    exact (decreasing_ind h.obstruction.shifted).compare lt hi hj
  · exact h.interaction_nonneg (result s k G H) h.mono_result (fun B i j => q B i j ^ 2)
      (fun _ _ _ => sq_nonneg _)

end Candidate
end EMCProof
