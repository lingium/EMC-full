module

public import EMCProof.Buckets
public import EMCProof.Primal

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
open Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Sparse
noncomputable section

noncomputable def core := expandedEqRows ++ expandedBaseRows ++ expandedBaseData
noncomputable def extra := expandedTraceRows ++ expandedTraceData

def permute (b : Bool) (w : ℕ → ℝ) (i : ℕ) :=
  if b then
    if i < 16 then w i
    else if i < 2062 then w (i+218)
    else if i < 2280 then w (i-2046)
    else w i
  else w i

def Collated (l : List Row) (i : ℕ) (c : Columns) :=
  ∀ s f w, total s f w c = sumOn w (evaluate s f) i l

theorem from_transpose {l : List Row} {i : ℕ} {c : Columns}
    (h : transpose 14 (l.zipIdx i) = c) : Collated l i c :=
  h ▸ fun s f w => transpose_ok s f w 14 (l.zipIdx i)

theorem glue {l r : List Row} {i j : ℕ} {a b c : Columns}
    (x : Collated l i a) (y : Collated r j b) (size : i+l.length = j)
    (e : addition.sum a b = c) : Collated (l++r) i c := by
  intro s f w
  rw [← e,total_add,concat,size,x s f w,y s f w]

theorem changeRows {l r : List Row} {i : ℕ} {c : Columns} (e : l = r)
    (h : Collated r i c) : Collated l i c := e.symm ▸ h

theorem core_length : core.length = 2062 := by decide +kernel
theorem short_length : (expandedEqRows++expandedBaseRows).length = 16 := by decide +kernel
theorem data_length : expandedBaseData.length = 2046 := by decide +kernel
theorem trace_length : expandedTraceRows.length = 218 := by decide +kernel

theorem reindex (b : Bool) (v : Row → ℝ) (w : ℕ → ℝ) :
    sumOn (permute b w) v 0 (core ++ if b then extra else []) =
      sumOn w v 0 (data b) := by
  cases b with
  | false => simp [core,data,front,back,show permute false w = w from rfl]
  | true =>
    let p := permute true w
    let A := expandedEqRows++expandedBaseRows
    have ha : A.length = 16 := short_length
    have e : sumOn p v 0 A = sumOn w v 0 A :=
      substitute v _ _ _ (by intro k hk; rw [ha] at hk; simp [p,permute,hk])
    have f : sumOn p v 16 expandedBaseData = sumOn w v 234 expandedBaseData := by
      refine substitute v _ _ _ ?_
      intro k hk
      rw [data_length] at hk
      unfold p permute
      rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_left (by omega)]
      exact congrArg w (by omega)
    have g : sumOn p v 2062 expandedTraceRows = sumOn w v 16 expandedTraceRows := by
      refine substitute v _ _ _ ?_
      intro k hk
      rw [trace_length] at hk
      unfold p permute
      rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
      exact congrArg w (by omega)
    have h : sumOn p v 2280 expandedTraceData = sumOn w v 2280 expandedTraceData := by
      refine substitute v _ _ _ ?_
      intro k _
      unfold p permute
      rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    change sumOn p v 0 ((A ++ expandedBaseData) ++ (expandedTraceRows ++ expandedTraceData)) =
      sumOn w v 0 ((A ++ expandedTraceRows) ++ (expandedBaseData ++ expandedTraceData))
    have ab : (A ++ expandedBaseData).length = 2062 := core_length
    have atc : (A ++ expandedTraceRows).length = 234 := by rw [List.length_append,ha,trace_length]
    rw [concat,concat _ _ _ A,concat _ _ _ expandedTraceRows,
      concat _ _ 0 (A++expandedTraceRows),concat _ _ 0 A,concat _ _ _ expandedBaseData,
      ab,atc,ha,trace_length,data_length]
    norm_num only
    rw [e,f,g,h]
    ring

end
end EMCProof.Sparse
