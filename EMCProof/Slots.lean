module

public import EMCProof.GramData

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
namespace EMCProof.Fast

def hasBounds (s : ℕ) := decide (4 < s+1)
def width (b : Bool) := if b then 234 else 16
def padding (b : Bool) := if b then 130 else 0

def orderIndex (tag : Bool) (i : ℕ) :=
  if tag then
    if i < 16 then i else if i < 2062 then i+218 else if i < 2280 then i-2046 else i
  else i

def inverseIndex (tag : Bool) (i : ℕ) :=
  if tag then
    if i < 16 then i else if i < 234 then i+2046 else if i < 2280 then i-218 else i
  else i

theorem inverse_order (b : Bool) (i : ℕ) : inverseIndex b (orderIndex b i) = i := by
  cases b
  · rfl
  simp only [inverseIndex,orderIndex,ite_true]
  split_ifs <;> omega

def original (a : Plan) (wide tag : Bool) (i : ℕ) : Slot :=
  let cut := width tag
  let j := if i < cut then i else i-padding wide
  if cut ≤ i ∧ i < cut+padding wide then blank else a (inverseIndex tag j)

theorem padding_eq (s : ℕ) : padding (hasBounds s) = if s+1 ≤ 4 then 0 else 130 := by
  by_cases e : 4 < s+1
  · simp [padding,hasBounds,e,not_le.mpr e]
  simp [padding,hasBounds,e,le_of_not_gt e]

theorem unpad (a : Plan) (v tag : Bool) (i : ℕ) :
    original a v tag (if i < width tag then i else i+padding v) = a (inverseIndex tag i) := by
  by_cases t : i < width tag
  · simp [original,t,not_le.mpr t]
  unfold original
  rw [ite_eq_right t,ite_eq_right (by omega),Nat.add_sub_cancel,ite_eq_right (by omega)]

def sizes (wide tag : Bool) :=
  List.replicate ((if tag then 228 else 10)+padding wide) 1 ++
  common ++ (if tag then more else [])

def Consistent (a : Plan) : Prop :=
  ∀ wide tag, verify (original a wide tag) 6 (sizes wide tag) = true

theorem sizes_eq (s : ℕ) (z : Region) :
    sizes (hasBounds s) (marked z) = shapes (s+1) z := by
  unfold sizes shapes singles
  rw [List.append_assoc,padding_eq]

end EMCProof.Fast
