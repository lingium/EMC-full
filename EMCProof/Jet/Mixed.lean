module

public import EMCProof.Jet.GridSegment
public import EMCProof.Jet.Literals

@[expose] public section

/-!
The same pair of truncated series works in all four combinations of
bounded and unbounded axes when s ≥ 9. The input region never crosses
a change in the formula for a moment.
-/
namespace EMCProof.Jet
open Erdos1020 Erdos1020.Slice Erdos1020.Slice.Parameters Erdos1020.Slice.Traces
open Pencil.Calc Erdos1020.Domains Erdos1020.Slice.Traces.Moments

def orderX (s : ℕ) := if 24 ≤ s then 14 else 21
def orderY (k : ℕ) := if 24 ≤ k then 14 else if 9 ≤ k then 19 else if 5 ≤ k then 29 else 57

theorem horizontal {s m : ℕ} (lo : 9 ≤ s) (b : s ≤ m) : CoversX m (orderX s) := by
  unfold CoversX orderX
  split <;> omega

theorem vertical {k r : ℕ} (lo : 3 ≤ k) (b : k ≤ r+1) : CoversY r (orderY k) := by
  unfold CoversY orderY
  split_ifs <;> omega

def mixedOne (d : Degree) (s k : ℕ) (x y : Box) : Data Box :=
  letI := arithmetic d
  priceSeries (orderX s) x y (initial y (orderY k)) (coefficient y) haze

def mixed (d : Degree) (s k : ℕ) (x y : Box) : Prices :=
  ⟨mixedOne d s k x y,mixedOne d s k x (nextY d y)⟩

variable {t : At} {x y : Box} {m r s k : ℕ}

theorem mixedOne_ok (fit : Suitable t.d) (hs : 9 ≤ s) (hm : s ≤ m) (kr : 3 ≤ k) (km : k ≤ r+1)
    (h : encloses t x (reciprocal m)) (v : encloses t y (reciprocal r)) :
    Related (encloses t) (mixedOne t.d s k x y) (form (exactInputs m r)) := by
  let := arithmetic t.d
  exact (sound fit).priceSeries_ok (horizontal hs hm) (vertical kr km) h v
    ((sound fit).initial v _) ((sound fit).coefficient v) (haze_ok t)

theorem mixed_ok (fit : Suitable t.d) (hs : 9 ≤ s) (hm : s ≤ m) (kr : 3 ≤ k) (km : k ≤ r)
    (h : encloses t x (reciprocal m)) (v : encloses t y (reciprocal r)) :
    Prices.Ok t (mixed t.d s k x y) m r :=
  ⟨mixedOne_ok fit hs hm kr (by omega) h v,
   mixedOne_ok fit hs hm kr (by omega) h (nextY_ok fit (by omega) v)⟩

theorem mixedBox {d : Degree} {a b : Band} (hd : Suitable d)
    (u : 0 < d.x) (v : 0 < d.y)
    (p : 9 ≤ a.lo) (q : 3 ≤ b.lo) (h : a.contains m) (j : b.contains r) :
    ∃ t : At, t.d = d ∧ Prices.Ok t (mixed d a.lo b.lo (a.fit 1) (b.fit d.pitch)) m r := by
  obtain ⟨x,w,e⟩ := Band.reaches (by omega) h
  obtain ⟨y,z,f⟩ := Band.reaches (by omega) j
  let t : At := ⟨d,x,y,w,z⟩
  exact ⟨t,rfl,mixed_ok (t := t) hd p h.1 q j.1 (a.x_ok u e) (b.y_ok v f)⟩

noncomputable def acceptMixed (z : Region) (d : Degree) (a b : Band) (u : Payload) :=
  accepts z d (Wire.area a.lo b.lo) (mixed d a.lo b.lo (a.fit 1) (b.fit d.pitch)) u

def Band.stable (a : Band) := 24 ≤ a.lo ∨ 0 < a.hi ∧ a.hi < 24
instance (a : Band) : Decidable a.stable := by unfold Band.stable;infer_instance

theorem Band.constant {a : Band} {i : ℕ} (ok : a.stable) (h : a.contains i) :
    24 ≤ i ↔ 24 ≤ a.lo := by
  unfold stable at ok
  unfold contains at h
  omega

theorem certifyMixed {z : Region} {x y : Band} {d : Degree} {u : Payload} (hz : z ≠ .high)
    (shape : Suitable d ∧ 0 < d.x ∧ 0 < d.y ∧ 9 ≤ x.lo ∧ 3 ≤ y.lo ∧ x.stable ∧ y.stable)
    (ok : acceptMixed z d x y u = true) : Ruling z x y := by
  obtain ⟨hd,dx,dy,p,q,f,g⟩ := shape
  intro s k i j
  have b : 9 ≤ s := p.trans i.1
  have c : 3 ≤ k := q.trans j.1
  exact verified (by omega) c hz hd (a := Wire.area x.lo y.lo)
    (by simp [Wire.area,show ¬s ≤ 3 by omega,show ¬x.lo ≤ 3 by omega,
      Band.constant f i,Band.constant g j])
    (mixedBox hd dx dy p q i j) ok

end EMCProof.Jet
