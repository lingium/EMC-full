module

public import EMCProof.Jet.Newton
public import Vendor.Adapted.Precision
public import Vendor.Erdos1020General.Group47SymbolTurn

@[expose] public section

/-! Two adjacent exact prices, and the scaled difference at the higher rank. -/
namespace EMCProof.Jet
open Erdos1020 Erdos1020.Slice Erdos1020.Slice.Parameters Erdos1020.Slice.Traces
open Pencil.Calc

structure Prices where
  high : Data Box
  low : Data Box
def Prices.gap (d : Degree) (p : Prices) :=
  ratio d p.high.change ((Box.exact S 1).add (mul d p.high.x p.high.y).flip)

def Prices.Ok (t : At) (p : Prices) (m r : ℕ) :=
  Related (encloses t) p.high (form (exactInputs m r)) ∧
  Related (encloses t) p.low (form (exactInputs m (r-1)))

def haze : Box := ⟨0,0,2^8,0⟩
theorem haze_ok (t : At) (x : ℝ) (h : |x| ≤ longError) : encloses t haze x := by
  intro _
  refine ⟨_,_,_,_,Given.single t t.d 0,Given.single t t.d 0,?_⟩
  obtain ⟨l,u⟩ := abs_le.mp h
  simp only [haze,S,Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat]
  unfold longError at l u
  constructor <;> linarith

def linesX (d : Degree) (r : ℕ) (x : Box) : Prices :=
  letI := arithmetic d
  ⟨horizontal r x, horizontal (r-1) x⟩
def nextY (d : Degree) (y : Box) := ratio d y ((Box.exact S 1).add y.flip)
def linesY (d : Degree) (m : ℕ) (y : Box) : Prices :=
  letI := arithmetic d
  ⟨vertical m y, vertical m (nextY d y)⟩
def cornerOne (d : Degree) (x y : Box) : Data Box :=
  letI := arithmetic d
  extended x y (initial y 14) (coefficient y) haze
def both (d : Degree) (x y : Box) : Prices :=
  ⟨cornerOne d x y,cornerOne d x (nextY d y)⟩

variable {t : At} {x y : Box} {m r : ℕ}

theorem nextY_ok (fit : Suitable t.d) (hr : 2 ≤ r) (h : encloses t y (reciprocal r)) :
    encloses t (nextY t.d y) (reciprocal (r-1)) := by
  let := arithmetic t.d
  rw [rec_prev hr,sub_eq_add_neg]
  exact encloses.ratio fit h (((sound fit).one).plus h.flip)

theorem horizontal_ok (fit : Suitable t.d) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : encloses t x (reciprocal m)) :
    Related (encloses t) (@horizontal Box (arithmetic t.d) r x) (form (exactInputs m r)) := by
  let := arithmetic t.d
  have a := (sound fit).horizontal h r
  rw [lineX,pairAtX_eq hm hr] at a
  exact a

theorem vertical_ok (fit : Suitable t.d) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : encloses t y (reciprocal r)) :
    Related (encloses t) (@vertical Box (arithmetic t.d) m y) (form (exactInputs m r)) := by
  let := arithmetic t.d
  have a := (sound fit).vertical h m
  rw [lineY,pairAtY_eq hm hr] at a
  exact a

theorem cornerOne_ok (fit : Suitable t.d) (hm : 24 ≤ m) (hr : 23 ≤ r)
    (h : encloses t x (reciprocal m)) (k : encloses t y (reciprocal r)) :
    Related (encloses t) (cornerOne t.d x y) (form (exactInputs m r)) := by
  let := arithmetic t.d
  exact (sound fit).extended_ok hm hr h k ((sound fit).initial k 14)
    ((sound fit).coefficient k) (haze_ok t)

theorem linesX_ok (fit : Suitable t.d) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (h : encloses t x (reciprocal m)) : Prices.Ok t (linesX t.d r x) m r :=
  ⟨horizontal_ok fit hm (by omega) h,horizontal_ok fit hm (by omega) h⟩

theorem linesY_ok (fit : Suitable t.d) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (h : encloses t y (reciprocal r)) : Prices.Ok t (linesY t.d m y) m r :=
  ⟨vertical_ok fit hm (by omega) h,
   vertical_ok fit hm (by omega) (nextY_ok fit (by omega) h)⟩

theorem both_ok (fit : Suitable t.d) (hm : 24 ≤ m) (hr : 24 ≤ r)
    (h : encloses t x (reciprocal m)) (k : encloses t y (reciprocal r)) :
    Prices.Ok t (both t.d x y) m r :=
  ⟨cornerOne_ok fit hm (by omega) h k,
    cornerOne_ok fit hm (by omega) h (nextY_ok fit (by omega) k)⟩

theorem Prices.Ok.gap {p : Prices} (h : p.Ok t m r) (fit : Suitable t.d)
    (_hm : 2 ≤ m) (_hr : 3 ≤ r) :
    encloses t (p.gap t.d) (Symbolic.target (exactInputs m r)).g := by
  let := arithmetic t.d
  have a : encloses t (Box.exact S 1) 1 := (sound fit).one
  rw [Symbolic.target]
  simp only [sub_eq_add_neg]
  exact encloses.ratio fit h.1.change (a.plus (encloses.mul fit h.1.x h.1.y).flip)

end EMCProof.Jet
