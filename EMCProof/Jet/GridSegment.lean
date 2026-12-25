module

public import EMCProof.Jet.Verify

@[expose] public section

/-!
One reciprocal-variable identity can also replace consecutive points of
the finite grid. The rank and area restrictions below identify the correct
version of each of the scalar expressions.
-/
open Erdos1020.Domains Erdos1020.Slice.Traces.Moments
namespace EMCProof.Jet
noncomputable section

def acceptsGridY (z : Region) (d : Degree) (s : ℕ) (y : Band) (u : Payload) :=
  accepts z d (if s ≤ 3 then .four else .grid) (linesY d s (y.fit d.pitch)) u
def acceptsGridX (z : Region) (d : Degree) (x : Band) (k : ℕ) (u : Payload) :=
  accepts z d .grid (linesX d k (x.fit 1)) u

theorem certifyGridY {z : Region} {y : Band} {d : Degree} {s : ℕ} {u : Payload}
    (hz : z ≠ .high)
    (shape : Suitable d ∧ 0 < d.y ∧ 2 ≤ s ∧ s < 24 ∧ 3 ≤ y.lo ∧ 0 < y.hi ∧ y.hi < 24)
    (ok : acceptsGridY z d s y u = true) : Ruling z (.point s) y := by
  obtain ⟨hd,dy,p,q,r,w,b⟩ := shape
  intro s' k i j
  have eq := Band.fixed (show 0 < s by omega) i
  subst s'
  have v : 3 ≤ k := r.trans j.1
  have lt : k < 24 := (j.2.resolve_left w.ne').trans_lt b
  exact verified p v hz hd (a := if s ≤ 3 then .four else .grid)
    (by simp [Wire.area,not_le.mpr q,not_le.mpr lt])
    (stripY hd dy p r j) ok

theorem certifyGridX {z : Region} {x : Band} {d : Degree} {k : ℕ} {u : Payload}
    (hz : z ≠ .high)
    (shape : Suitable d ∧ 0 < d.x ∧ 4 ≤ x.lo ∧ 3 ≤ k ∧ k < 24 ∧ 0 < x.hi ∧ x.hi < 24)
    (ok : acceptsGridX z d x k u = true) : Ruling z x (.point k) := by
  obtain ⟨hd,dx,p,q,r,w,b⟩ := shape
  intro s k' i j
  obtain rfl : k' = k := Band.fixed (by omega) j
  have v : 4 ≤ s := p.trans i.1
  have lt : s < 24 := (i.2.resolve_left w.ne').trans_lt b
  exact verified (by omega) q hz hd (a := .grid)
    (by simp [Wire.area,show ¬ s ≤ 3 by omega,not_le.mpr lt,not_le.mpr r])
    (stripX hd dx (by omega) q i) ok

end
end EMCProof.Jet
