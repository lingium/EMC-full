module

public import Vendor.Adapted.TwoTails

@[expose] public section

/-!
The approximation and output rules follow PencilError and PencilCorner by
Rasmus Hjulskov (MIT, see Vendor/README.md). The power means and geometric factor
now have a joint bound for every rank. The orders in the two directions
can be chosen independently. The exponential orders remain fixed 26 and 8.
-/
namespace Erdos1020.Slice.Traces.Pencil.Calc
open Finset Parameters Weights
noncomputable section
variable {m r n j : ℕ} {x : ℝ}
def longError : ℝ := 1/2^56

theorem long_exp (hx : |x| ≤ 2) : |Real.exp x - Parameters.nest x 0 26| ≤ longError := by
  rw [nest_exp]
  refine (exp_rough (n := 27) (by norm_num; linarith)).trans ?_
  unfold Parameters.term
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num [longError,Nat.factorial]

/-- Keeping the factorial in the first omitted term makes eight terms
sufficient on the larger interval. -/
theorem ratio_exp (h : |x| ≤ 1/40) :
    ∃ g : ℝ, |g-relSeries 8 x| ≤ longError ∧ Real.exp x = 1+x*g := by
  by_cases z : x = 0
  · refine ⟨relSeries 8 x,?_,by simp [z]⟩
    simp [longError]
  let g := (Real.exp x-1)/x
  have e : Real.exp x = 1+x*g := by unfold g; field_simp; ring
  refine ⟨g,?_,e⟩
  have p : |x|/(((8+1:ℕ).succ:ℕ):ℝ) ≤ 1/40 :=
    (div_le_self (abs_nonneg x) (by norm_num)).trans h
  have a := exp_tail (by norm_num) (by norm_num) p
  rw [rel_eq, e,add_sub_add_left_eq_sub,← mul_sub,abs_mul,Parameters.term,pow_succ'] at a
  apply le_of_mul_le_mul_left _ (abs_pos.mpr z)
  refine a.trans ?_
  rw [mul_div_assoc,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x)
  exact (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 8) (by positivity))
    (by norm_num)).trans (by norm_num [longError,Nat.factorial])

def CoversX (m j : ℕ) := (24 ≤ m ∧ j=14) ∨ (9 ≤ m ∧ j=21)
def CoversY (r n : ℕ) :=
  (23 ≤ r ∧ n=14) ∨ (8 ≤ r ∧ n=19) ∨ (4 ≤ r ∧ n=29) ∨ (2 ≤ r ∧ n=57)

theorem CoversX.low (h : CoversX m j) : 9 ≤ m := by unfold CoversX at h;omega
theorem CoversY.low (h : CoversY r n) : 2 ≤ r := by unfold CoversY at h;omega

theorem cost_bound {b : ℕ} (l : b ≤ m) (p : 2 ≤ b) (n : ℕ) :
    AllRanks.cost (reciprocal m) n ≤ AllRanks.cost (1/(b:ℝ)) n := by
  have a := rec_cap l (by omega)
  have low := rec_pos (by omega : 1 ≤ m)
  have g : 0 < 1-1/(b:ℝ) := sub_pos.mpr (rec_lt p)
  have z := sub_le_sub_left a (1:ℝ)
  unfold AllRanks.cost
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ low.le a _)
      (g.le.trans z)).trans (div_le_div_of_nonneg_left (by positivity) g z)

theorem CoversX.price (h : CoversX m j) :
    AllRanks.cost (reciprocal m) j ≤ longError/2 := by
  rcases h with ⟨l,rfl⟩|⟨l,rfl⟩
  · exact (cost_bound l (by decide) _).trans (by norm_num [AllRanks.cost,longError])
  exact (cost_bound l (by decide) _).trans (by norm_num [AllRanks.cost,longError])

theorem CoversY.price (h : CoversY r n) :
    AllRanks.cost (reciprocal r) n ≤ longError/2 := by
  rcases h with ⟨l,rfl⟩|⟨l,rfl⟩|⟨l,rfl⟩|⟨l,rfl⟩ <;>
    exact (cost_bound l (by decide) _).trans (by norm_num [AllRanks.cost,longError])

theorem CoversX.change (h : CoversX m j) (hr : 2 ≤ r) :
    |deltaLog m r-H (reciprocal m) (reciprocal r) j| ≤ longError := by
  rw [H_eq (by omega)]
  rcases h with ⟨l,rfl⟩|⟨l,rfl⟩
  · exact (AllRanks.difference (by omega) hr (by norm_num) (low_x l) _).trans
      (by norm_num [AllRanks.tail,AllRanks.slopeCap,longError])
  have a : reciprocal m ≤ 1/9 := by
    simpa only [Nat.cast_ofNat] using rec_cap l (by decide)
  exact (AllRanks.difference l hr (by norm_num) a _).trans
    (by norm_num [AllRanks.tail,AllRanks.slopeCap,longError])

end
variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop}
section code
open scoped Arithmetic
open Arithmetic

def priceSeries (j : ℕ) (x y b : α) (f : ℕ → α) (e : α) :=
  let L := b+x*Calc.horner x f 0 j+e
  let h := Calc.horner x (fun i => f i*geometric x (i+1)) 0 j+e
  let d := Calc.nest L 0 26+e
  let z := square x*h
  let g := Calc.nest z 1 7+e
  output x y d (d*(1+z*g)) (d*h*g)

def extended (x y b : α) (f : ℕ → α) (e : α) := priceSeries 14 x y b f e
end code

namespace Sound
variable (s : Sound R) {m r n j : ℕ} {a b c d : α} {f : ℕ → α}
include s

theorem extendBound {x z : ℝ} (p : R a x) (q : ∀ t, |t| ≤ longError → R d t)
    (bnd : |z-x| ≤ longError) : R (A.plus a d) z := by
  simpa only [add_sub_cancel] using s.plus p (q _ bnd)

set_option maxHeartbeats 2000000 in
theorem priceSeries_ok (cx : CoversX m j) (cy : CoversY r n)
    (p : R a (reciprocal m)) (q : R b (reciprocal r))
    (base : R c (-(∑ i ∈ range (n+1), (reciprocal r)^i/((i:ℝ)+1))))
    (coef : ∀ i, R (f i) (coeff (reciprocal r) i))
    (err : ∀ t, |t| ≤ longError → R d t) :
    Related R (priceSeries j a b c f d) (form (exactInputs m r)) := by
  have hm := cx.low
  have hr := cy.low
  have pl := s.plus base (s.times p (s.horner p coef 0 j))
  have ph := s.horner p (fun i => s.times (coef i) (s.geometric p (i+1))) 0 j
  have price : AllRanks.cost (reciprocal r) n + AllRanks.cost (reciprocal m) j ≤ longError := by
    linarith only [cx.price,cy.price]
  have l := s.extendBound pl err ((AllRanks.combined hm hr n j).trans price)
  have h := s.extendBound ph err (cx.change hr)
  have v := s.extendBound (s.nest l 0 26) err (long_exp (AllRanks.bounded hm hr))
  rw [AllRanks.restore hm hr] at v
  have z := s.times (s.square p) h
  obtain ⟨g,eg,eq⟩ := ratio_exp (AllRanks.small hm hr).le
  have gn := s.nest z 1 7
  rw [nest_rel] at gn
  have gp := s.extendBound gn err eg
  have D := s.times v (s.plus s.one (s.times z gp))
  have u : failure (m+1) r * (1+change m r*g) = failure m r := by
    rw [← eq,AllRanks.recover hm hr]
  unfold change at u
  rw [u] at D
  have exactD : failure m r - failure (m+1) r =
      (reciprocal m)^2*(failure (m+1) r*deltaLog m r*g) := by linarith only [u]
  have result := s.output p q v D (s.times (s.times v h) gp)
  rw [pack_eq (by omega) (by omega) exactD] at result
  exact result

theorem extended_ok (hm : 24 ≤ m) (hr : 23 ≤ r) (p : R a (reciprocal m)) (q : R b (reciprocal r))
    (base : R c (-(∑ i ∈ range 15, (reciprocal r)^i/((i:ℝ)+1))))
    (coef : ∀ i, R (f i) (coeff (reciprocal r) i))
    (err : ∀ t, |t| ≤ longError → R d t) :
    Related R (extended a b c f d) (form (exactInputs m r)) :=
  s.priceSeries_ok (n := 14) (j := 14) (Or.inl ⟨hm,rfl⟩) (Or.inl ⟨hr,rfl⟩)
    p q base coef err

end Sound
end Erdos1020.Slice.Traces.Pencil.Calc
