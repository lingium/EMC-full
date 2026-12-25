module

public import Vendor.Adapted.Far06SectionTransfer
public import Vendor.Erdos1020General.PencilFront

@[expose] public section

/- Adapted from Rasmus Hjulskov, v2.0.0, MIT. See Vendor/README.md.
The scalar table and inequalities are checked in the kernel. -/

/- Erdos1020General/SectionInterval.lean -/
section SrcSectionInterval
/-! A reciprocal rank interval, with zero as a sentinel for no upper bound. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

open Parameters
variable {k r i j : ℕ}

def Within (i j r : ℕ) : Prop := i ≤ r ∧ (j = 0 ∨ r ≤ j)
def Covers (k i j : ℕ) : Prop :=
  ∀ r, 3 ≤ r → Within i j r → Finish ((k+1)*r-1) k r

def around (l u : Ball) : Ball :=
  ((u.add l).div (Ball.one 2)).add (((u.sub l).div (Ball.one 2)).mul Ball.span)

def ranks (i j : ℕ) :=
  around (if j = 0 then Ball.one 0 else reci j) (reci i)

def intervalCheck (k i j : ℕ) (h : Hint) :=
  passes Ball.pos (Traces.Pencil.Calc.vertical k (ranks i j)) h

theorem interpolate {l x y : ℝ} (a : l ≤ x) (b : x ≤ y) :
    ∃ t, |t| ≤ 1 ∧ x = (y+l)/2+(y-l)/2*t := by
  rcases (a.trans b).eq_or_lt with h | h
  · exact ⟨0,by norm_num,by linarith⟩
  have p := sub_pos.mpr h
  refine ⟨(2*x-y-l)/(y-l),?_,?_⟩
  · rw [abs_le]
    constructor
    · rw [le_div_iff₀ p]; linarith
    · rw [div_le_iff₀ p]; linarith
  · field_simp
    ring

theorem around_fits {p q : Ball} {l x y : ℝ} (a : l ≤ x) (b : x ≤ y)
    (lo : p.Fits l) (hi : q.Fits y) : (around p q).Fits x := by
  obtain ⟨t,c,h⟩ := interpolate a b
  rw [h]
  have two : (Ball.one 2).Fits 2 := by simpa using Ball.one_fits 2
  exact ((hi.add lo).divide two (fun _ => rfl)).add
    (((hi.sub lo).divide two (fun _ => rfl)).mul (Ball.span_fits c))

theorem ranks_fits (hr : 3 ≤ r) (hi : 1 ≤ i) (w : Within i j r) :
    (ranks i j).Fits (reciprocal r) := by
  have b : reciprocal r ≤ reciprocal i :=
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast w.1)
  unfold ranks
  split_ifs with h
  · exact around_fits (rec_pos (by omega : 1 ≤ r)).le b
      (by simpa using Ball.one_fits 0) (Ball.closed.toSound.reci i)
  have a : reciprocal j ≤ reciprocal r :=
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < r))
      (by exact_mod_cast (w.2.resolve_left h))
  exact around_fits a b (Ball.closed.toSound.reci j) (Ball.closed.toSound.reci i)

theorem covered {h : Hint} (hk : 2 ≤ k) (hi : 1 ≤ i) (ok : intervalCheck k i j h = true) :
    Covers k i j := by
  intro r hr w
  apply finite_test (v := @Hint.read ℝ reals h) hk hr rfl
  rw [← lineY_eq hk hr]
  exact passes_ok Ball.closed.toSound (fun _ _ h t => h.strict t)
    (Ball.closed.toSound.vertical (ranks_fits hr hi w) k) ok

theorem Covers.join {m : ℕ} (a : Covers k i m) (b : Covers k (m+1) j) :
    Covers k i j := by
  intro r hr h
  rcases le_or_gt r m with p | p
  · exact a r hr ⟨h.1,Or.inr p⟩
  · exact b r hr ⟨p,h.2⟩

end Erdos1020.Slice.Ordered.Sections
end SrcSectionInterval

/- Erdos1020General/SectionSeries.lean -/
section SrcSectionSeries
/-! Read successive closed rank intervals. The next interval starts one rank
after the previous upper bound, and the final right endpoint is prescribed. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

abbrev Step := ℕ × Hint

def runs (k j : ℕ) (last : Hint) : List Step → ℕ → Bool
  | [], i => intervalCheck k i j last
  | (u,h)::xs, i => intervalCheck k i u h && runs k j last xs (u+1)

theorem runs_ok {k i j : ℕ} {last : Hint} {l : List Step} (hk : 2 ≤ k) (hi : 1 ≤ i)
    (ok : runs k j last l i = true) : Covers k i j := by
  induction l generalizing i with
  | nil => exact covered hk hi ok
  | cons p tail ih =>
    obtain ⟨u,h⟩ := p
    rw [runs,Bool.and_eq_true] at ok
    exact (covered hk hi ok.1).join (ih (by omega) ok.2)

end Erdos1020.Slice.Ordered.Sections
end SrcSectionSeries
