module

public import EMCProof.Normal.Scale
public import Vendor.Erdos1020General.Group47SymbolTurn
public import EMCProof.Table

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Slice Erdos1020.Slice.Parameters
open Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Normal
open EMCProof.Normal.Part

/-- For the two adjacent avoidances the same divided difference suffices. -/
def difference : Form :=
  let a := Term.sub .one (.atom Atom.y)
  let l := Term.add a (.mul (.atom .b) (.atom .y))
  let r := Term.add a (.mul (.atom .B) (.atom .y))
  .div (.mul (.neg (.atom .gap)) (.mul a a)) (.mul l r)
def basic : Atom → Form
  | .diff => difference
  | i => .atom i

noncomputable section
def source (q : Symbolic.Point) : Atom → ℝ
  | .x => q.m
  | .y => q.r
  | .b => q.b
  | .B => q.B
  | .bt => q.bt
  | .Bt => q.Bt
  | .gap => q.g
  | .diff => -q.g*((1-q.r)*(1-q.r))/((1-q.r+q.b*q.r)*(1-q.r+q.B*q.r))

def values (e : Atom → ℝ) (v : Scalar → ℝ) (i : Scalar) :=
  e .x^(-orderX i) * e .y^(-orderY i) * v i
def env (m r : ℕ) (z : Region) (hm : 2 ≤ m) (hr : 3 ≤ r) : Env where
  atom := source (Symbolic.target (exactInputs m r))
  arg := values (source (Symbolic.target (exactInputs m r))) (Sparse.coefficientsAt m r z)
  hx := (rec_pos (show 1 ≤ m by omega)).ne'
  hy := (rec_pos (show 1 ≤ r by omega)).ne'

theorem diff_eq {s : Wire.Vars} (h : Wire.Safe s) :
    let x := 1/s.m
    let y := 1/s.r
    let g := (s.B-s.b)*s.m
    x*(-g*((1-y)*(1-y))/((1-y+s.b*y)*(1-y+s.B*y))) =
      Wire.avoidAt s.r s.b - Wire.avoidAt s.r s.B := by
  have m : 0 < s.m := lt_of_lt_of_le (by norm_num) h.hm
  have a : 0 < s.r-1 := sub_pos.mpr (lt_of_lt_of_le (by norm_num) h.hr)
  have r : 0 < s.r := lt_of_lt_of_le (by norm_num) h.hr
  have b := h.b.1
  have c := h.B.1
  dsimp only [Wire.avoidAt]
  rw [show 1-1/s.r+s.b*(1/s.r) = (s.r-1+s.b)/s.r by field_simp,
      show 1-1/s.r+s.B*(1/s.r) = (s.r-1+s.B)/s.r by field_simp]
  have d : 0 < s.r-1+s.b := add_pos a b
  have e : 0 < s.r-1+s.B := add_pos a c
  field_simp
  ring

variable {m r : ℕ} {z : Region} (hm : 2 ≤ m) (hr : 3 ≤ r)
include hm hr

theorem laws (z : Region) : Laws (env m r z hm hr) (Sparse.coefficientsAt m r z) where
  regular i := by
    let e := env m r z hm hr
    have u := zpow_ne_zero (orderX i) e.hx
    have v := zpow_ne_zero (orderY i) e.hy
    change e.atom .x ^ orderX i * e.atom .y ^ orderY i *
      (e.atom .x ^ (-orderX i) * e.atom .y ^ (-orderY i) * Sparse.coefficientsAt m r z i) = _
    rw [zpow_neg,zpow_neg]
    field_simp
  gap := by
    simp only [env,Symbolic.target_eq hm hr,Symbolic.actual,Symbolic.Point.flip,source]
    change (m:ℝ)⁻¹*(((Wire.source m r).B-(Wire.source m r).b)*m) =
      (Wire.source m r).B-(Wire.source m r).b
    have : (m:ℝ) ≠ 0 := by positivity
    field_simp
  diff := by
    simp only [env,Symbolic.target_eq hm hr,Symbolic.actual,Symbolic.Point.flip,source]
    simpa only [one_div,Sparse.coefficientsAt,Code.numeric,Wire.numeric] using diff_eq (Wire.safe hm hr)

theorem first (z : Region) (i : Code.Field) :
    val (env m r z hm hr) (core i) = Code.Field.atVars (Wire.source m r) i := by
  cases i <;> simp [core,plain,val,Env.read,env,Code.value,source,Symbolic.target,
    exactInputs,reciprocal,Code.Field.atVars,Wire.source]

omit hm hr in
theorem prob_orders (p : Wire.Pop) (j : Site) (n : ℕ) :
    let u := primitive (Symbolic.ratio (rankSize j) (sampleSize p) n)
    u.x = n ∧ u.y = 0 := by
  have r (i : ℕ) :
      (primitive (.sub (rankSize j) (.nat i))).x = 0 ∧
      (primitive (.sub (rankSize j) (.nat i))).y = -1 := by
    cases j <;> constructor <;> rfl
  have b (i : ℕ) :
      (primitive (.sub (sampleSize p) (.nat i))).x = -1 ∧
      (primitive (.sub (sampleSize p) (.nat i))).y = -1 := by
    cases p <;> constructor <;> rfl
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let d := primitive (Symbolic.ratio (rankSize j) (sampleSize p) n)
    let a := primitive (.sub (rankSize j) (.nat n))
    let bb := primitive (.sub (sampleSize p) (.nat n))
    change d.x + a.x - bb.x = ↑(n+1) ∧ d.y + a.y - bb.y = 0
    unfold d a bb
    obtain ⟨ix,iy⟩ := ih
    rw [ix,iy,(r n).1,(r n).2,(b n).1,(b n).2]
    omega

def appropriate (a : Wire.Area) (z : Region) (i : Scalar) : Bool :=
  let t := primitive (Symbolic.argument a z i)
  decide (orderX i ≤ t.x ∧ orderY i ≤ t.y)

set_option maxHeartbeats 5000000 in
omit hm hr in
theorem allowed (a : Wire.Area) (z : Region) (i : Scalar) : appropriate a z i = true := by
  cases i with
  | rank i => cases i <;> rfl
  | prob p i n =>
    apply decide_eq_true
    simp only [Symbolic.argument,orderX,orderY]
    obtain ⟨u,v⟩ := prob_orders p i n
    exact ⟨u.ge,v.ge⟩
  | name i =>
    cases i <;> first | rfl | cases z <;> first | rfl | cases a <;> decide +kernel

theorem normalized_ok (z : Region) (i : Scalar) :
    (env m r z hm hr).read (normalized (Wire.area m r) z i) = (env m r z hm hr).arg i := by
  let e := env m r z hm hr
  let t := primitive (Symbolic.argument (Wire.area m r) z i)
  have a : orderX i ≤ t.x ∧ orderY i ≤ t.y := of_decide_eq_true (allowed _ _ i)
  have p := lower_val e a.1 a.2
  have u := primitive_ok e (Wire.source m r) (first hm hr z) (Symbolic.argument (Wire.area m r) z i)
  rw [Symbolic.argument_eq] at u
  have j : val e ⟨orderX i,orderY i,normalized (Wire.area m r) z i⟩ =
      Sparse.coefficientsAt m r z i := p.trans u
  exact via e _ _ j

end
end EMCProof.Normal
