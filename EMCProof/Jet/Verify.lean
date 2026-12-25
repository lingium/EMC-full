module

public import EMCProof.Jet.Joined
public import EMCProof.Jet.Flat
public import EMCProof.Jet.Witness

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
namespace EMCProof.Jet
noncomputable section

def compute (b : Bool) : Engine := if b then markedLinear else linear
theorem program (b : Bool) : Exact (tariff b) (Sparse.selected b) (compute b) := by
  rw [compute,linear_eq,marked_eq]
  cases b
  · exact computeCore0To602_ok
  exact computeTag0To1891_ok

def accepts (z : Region) (d : Degree) (a : Wire.Area) (p : Prices) (u : Payload) :=
  (compute (marked z) (tier a z) d (inputs d p) (params d p a z) (decode d u)).passes
def Ruling (z : Region) (x y : Band) : Prop :=
  ∀ s k, x.contains s → y.contains k → ∀ f, ¬ BoundedRows s k z (cells s z f)

theorem verified {s k : ℕ} {z : Region} {d : Degree} {a : Wire.Area} {p : Prices} {u : Payload}
    (hs : 2 ≤ s) (hk : 3 ≤ k) (hz : z ≠ .high) (hd : Suitable d)
    (ha : a = Wire.area s k)
    (h : ∃ t : At, t.d = d ∧ Prices.Ok t p s k)
    (ok : accepts z d a p u = true) :
    ∀ f, ¬ BoundedRows s k z (cells s z f) := by
  obtain ⟨t,rfl,w⟩ := h
  subst a
  unfold accepts at ok
  rw [program (marked z) _ _ _ _ _] at ok
  have correct := faithful (t := t) hd u
  have check := Offset.sound (priceInputs hd w hs hk z) correct (Offset.decoded hd u) ok
  exact fun _ => tight p hs hk hz hd w correct check

def acceptX (z : Region) (d : Degree) (x : Band) (k : ℕ) (u : Payload) :=
  accepts z d .x (linesX d k (x.fit 1)) u
def acceptY (z : Region) (d : Degree) (s : ℕ) (y : Band) (u : Payload) :=
  accepts z d (if s ≤ 3 then .four else .y) (linesY d s (y.fit d.pitch)) u
def acceptXY (z : Region) (d : Degree) (x y : Band) (u : Payload) :=
  accepts z d .corner (both d (x.fit 1) (y.fit d.pitch)) u

variable {z : Region} {x y : Band} {d : Degree} {u : Payload}

theorem certifyX {k : ℕ} (hz : z ≠ .high)
    (shape : Suitable d ∧ 0 < d.x ∧ 24 ≤ x.lo ∧ 3 ≤ k ∧ k < 24)
    (ok : acceptX z d x k u = true) : Ruling z x (.point k) := by
  obtain ⟨hd,dx,p,q,r⟩ := shape
  intro s k' i j
  obtain rfl : k' = k := Band.fixed (by omega) j
  have v : 24 ≤ s := p.trans i.1
  exact verified (by omega) q hz hd (by simp [Wire.area,v,show ¬s ≤ 3 by omega,not_le.mpr r])
    (stripX hd dx (by omega) q i) ok

theorem certifyY {s : ℕ} (hz : z ≠ .high)
    (shape : Suitable d ∧ 0 < d.y ∧ 2 ≤ s ∧ s < 24 ∧ 24 ≤ y.lo)
    (ok : acceptY z d s y u = true) : Ruling z (.point s) y := by
  obtain ⟨hd,dy,p,q,r⟩ := shape
  intro s' k i j
  have eq := Band.fixed (show 0 < s by omega) i
  subst s'
  have v : 24 ≤ k := r.trans j.1
  exact verified p (by omega) hz hd (a := if s ≤ 3 then .four else .y)
    (by simp [Wire.area,v,not_le.mpr q])
    (stripY hd dy p (by omega) j) ok

theorem certifyXY (hz : z ≠ .high)
    (shape : Suitable d ∧ 0 < d.x ∧ 0 < d.y ∧ 24 ≤ x.lo ∧ 24 ≤ y.lo)
    (ok : acceptXY z d x y u = true) : Ruling z x y := by
  obtain ⟨hd,dx,dy,p,q⟩ := shape
  intro s k i j
  have b : 24 ≤ s := p.trans i.1
  have c : 24 ≤ k := q.trans j.1
  exact verified (by omega) (by omega) hz hd (a := .corner)
    (by simp [Wire.area,b,c,show ¬s ≤ 3 by omega])
    (productBox hd dx dy p q i j) ok

theorem Ruling.splitX {a b c : ℕ}
    (l : Ruling z ⟨a,c⟩ y) (r : Ruling z ⟨c+1,b⟩ y) : Ruling z ⟨a,b⟩ y := by
  intro s k h j
  by_cases le : s ≤ c
  · exact l s k ⟨h.1,Or.inr le⟩ j
  exact r s k ⟨Nat.lt_of_not_ge le,h.2⟩ j

theorem Ruling.splitY {a b c : ℕ}
    (l : Ruling z x ⟨a,c⟩) (r : Ruling z x ⟨c+1,b⟩) : Ruling z x ⟨a,b⟩ := by
  intro s k h j
  by_cases le : k ≤ c
  · exact l s k h ⟨j.1,Or.inr le⟩
  exact r s k h ⟨Nat.lt_of_not_ge le,j.2⟩
end
end EMCProof.Jet
