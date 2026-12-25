module

public import EMCProof.Jet.GridSegment
public import EMCProof.Layers

@[expose] public section

open Erdos1020 Erdos1020.Domains

namespace EMCProof.Jet
def Complete (x y : Band) := ∀ s k, x.contains s → y.contains k → Fast.Clear s k

theorem five {x y : Band} (lo : 0 < x.hi ∧ x.hi < 24) (a : Ruling .low x y) (b : Ruling .middle x y)
    (c : Ruling .far x y) (d : Ruling .small x y)
    (f : Ruling .large x y) : Complete x y := by
  intro s k i j
  exact Fast.combine ((i.2.resolve_left lo.1.ne').trans_lt lo.2) (a s k i j) (b s k i j) (c s k i j)
    (d s k i j) (f s k i j)

theorem four {x y : Band} (h : 8 ≤ x.lo) (lo : 0 < x.hi ∧ x.hi < 24)
    (a : Ruling .low x y) (b : Ruling .middle x y)
    (d : Ruling .small x y) (f : Ruling .large x y) : Complete x y := by
  intro s k i j
  exact Fast.combineFour (h.trans i.1) ((i.2.resolve_left lo.1.ne').trans_lt lo.2) (a s k i j) (b s k i j)
    (d s k i j) (f s k i j)

/-- For the short horizontal strips, the far zone stops at s = 7. -/
theorem shortStrip {y : Band} (a : Ruling .low ⟨4,23⟩ y)
    (b : Ruling .middle ⟨4,23⟩ y) (c : Ruling .far ⟨4,7⟩ y)
    (d : Ruling .small ⟨4,23⟩ y) (f : Ruling .large ⟨4,23⟩ y) : Complete ⟨4,23⟩ y := by
  intro s k i j
  have l : s < 24 := Nat.lt_succ_of_le (i.2.resolve_left (by decide))
  exact Fast.combineIf (a s k i j) (b s k i j)
    (fun h => c s k ⟨i.1,Or.inr (show s ≤ 7 by omega)⟩ j) (d s k i j)
    (fun m => (Nat.not_le.mpr l m).elim) (f s k i j)

theorem wide {y : Band} (a : Ruling .low .all y) (b : Ruling .middle .all y)
    (c : Ruling .small .all y) (d : Ruling .medium .all y) (f : Ruling .large .all y) :
    Complete .all y := by
  intro s k i j
  exact Fast.combineWide i.1 (a s k i j) (b s k i j) (c s k i j) (d s k i j) (f s k i j)

theorem complete_at {x y : Band} (e : Complete x y)
    {m r : ℕ} (hm : x.contains m) (hr : y.contains r) : Fast.Clear m r := e m r hm hr

theorem Band.here (m : ℕ) : (Band.point m).contains m := ⟨le_rfl,Or.inr le_rfl⟩

/-- Along a strip k is fixed, along a column s is fixed. -/
def Horizontal := ∀ k : ℕ, 3 ≤ k → k ≤ 23 → Complete .all (.point k)
def Vertical := ∀ s : ℕ, 2 ≤ s → s ≤ 23 → Complete (.point s) .all
def Interior := ∀ s : ℕ, 2 ≤ s → s ≤ 23 → Complete (.point s) ⟨9,23⟩
def ShortRanks := ∀ k : ℕ, 3 ≤ k → k ≤ 8 → Complete ⟨4,23⟩ (.point k)
theorem complete {s k : ℕ}
    (grid : ∀ m r, Required m r → m ≤ 23 → r ≤ 23 → Fast.Clear m r)
    (x : Horizontal) (y : Vertical) (b : Complete .all .all) :
    Rectangle s k := by
  intro m _ r _ h
  rcases Nat.lt_or_ge m 24 with i | i
  · rcases Nat.lt_or_ge r 24 with j | j
    · exact grid _ _ h (by omega) (by omega)
    exact y m h.1 (by omega) _ _ (Band.here _) (Band.unbounded j)
  rcases Nat.lt_or_ge r 24 with j | j
  · exact x r h.2.1 (by omega) _ _ (Band.unbounded i) (Band.here _)
  exact b _ _ (Band.unbounded i) (Band.unbounded j)

end EMCProof.Jet
