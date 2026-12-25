module

public import EMCProof.Table

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
namespace EMCProof.Fast

/-- Only regions still possible after the scalar estimates need matrix multipliers. -/
def Active (s : ℕ) (z : Region) := z ≠ .high ∧ (z = .medium → 24 ≤ s) ∧ (z = .far → s < 8)

structure Clear (s k : ℕ) : Prop where
  ruled : ∀ z : Region, Active s z → ∀ f, ¬ BoundedRows s k z (cells s z f)

theorem combineIf {s k : ℕ}
    (l : ∀ f, ¬ BoundedRows s k .low (cells s .low f))
    (m : ∀ f, ¬ BoundedRows s k .middle (cells s .middle f))
    (r : s < 8 → ∀ f, ¬ BoundedRows s k .far (cells s .far f))
    (a : ∀ f, ¬ BoundedRows s k .small (cells s .small f))
    (e : 24 ≤ s → ∀ f, ¬ BoundedRows s k .medium (cells s .medium f))
    (c : ∀ f, ¬ BoundedRows s k .large (cells s .large f)) :
    Clear s k := by
  constructor
  intro z hz
  cases z with
  | low => exact l
  | high => exact (hz.1 rfl).elim
  | middle => exact m
  | far => exact r (hz.2.2 rfl)
  | small => exact a
  | medium => exact e (hz.2.1 rfl)
  | large => exact c

theorem combine {s k : ℕ} (lo : s < 24)
    (l : ∀ f, ¬ BoundedRows s k .low (cells s .low f))
    (m : ∀ f, ¬ BoundedRows s k .middle (cells s .middle f))
    (r : ∀ f, ¬ BoundedRows s k .far (cells s .far f))
    (a : ∀ f, ¬ BoundedRows s k .small (cells s .small f))
    (c : ∀ f, ¬ BoundedRows s k .large (cells s .large f)) :
    Clear s k := combineIf l m (fun _ => r) a (fun h => (Nat.not_le.mpr lo h).elim) c

theorem combineFour {s k : ℕ} (hs : 8 ≤ s) (lo : s < 24)
    (l : ∀ f, ¬ BoundedRows s k .low (cells s .low f))
    (m : ∀ f, ¬ BoundedRows s k .middle (cells s .middle f))
    (a : ∀ f, ¬ BoundedRows s k .small (cells s .small f))
    (c : ∀ f, ¬ BoundedRows s k .large (cells s .large f)) :
    Clear s k := combineIf l m (fun h => (Nat.not_lt.mpr hs h).elim) a (fun h => (Nat.not_le.mpr lo h).elim) c

theorem combineWide {s k : ℕ} (hs : 24 ≤ s)
    (l : ∀ f, ¬ BoundedRows s k .low (cells s .low f))
    (m : ∀ f, ¬ BoundedRows s k .middle (cells s .middle f))
    (a : ∀ f, ¬ BoundedRows s k .small (cells s .small f))
    (e : ∀ f, ¬ BoundedRows s k .medium (cells s .medium f))
    (c : ∀ f, ¬ BoundedRows s k .large (cells s .large f)) :
    Clear s k := combineIf l m (fun h => by omega) a (fun _ => e) c

end EMCProof.Fast
