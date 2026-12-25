module

public import EMCProof.Normal.Source
public import EMCProof.Normal.Split

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Slice Erdos1020.Slice.Parameters
open Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Normal
noncomputable section

def reals (s : Wire.Vars) (a : Wire.Area) (z : Region) (h : Wire.Safe s) : Env :=
  let u := source ⟨{s with m := 1/s.m, r := 1/s.r},(s.B-s.b)*s.m⟩
  {atom := u, arg := values u (Code.numeric s a z)
   hx := by
     change 1/s.m ≠ 0
     have : 0 < s.m := lt_of_lt_of_le (by norm_num) h.hm
     positivity
   hy := by
     change 1/s.r ≠ 0
     have : 0 < s.r := lt_of_lt_of_le (by norm_num) h.hr
     positivity}

theorem real_ok (s : Wire.Vars) (a : Wire.Area) (z : Region) (h : Wire.Safe s) (i : Scalar) :
    let e := reals s a z h
    (factor i).Is e (e.arg i) := by
  have m : 0 < s.m := lt_of_lt_of_le (by norm_num) h.hm
  have r : 0 < s.r := lt_of_lt_of_le (by norm_num) h.hr
  have u : 0 < (s.m+1)*s.r-1-s.r := by nlinarith [h.hm,h.hr]
  have v : 0 < (s.m+1)*s.r-1-s.r-1 := by nlinarith [h.hm,h.hr]
  have h₁ : 0 < -1 + s.m*s.r := by linarith only [u]
  have h₂ : 0 < 2-s.m*s.r*3+s.m^2*s.r^2 := by linarith only [mul_pos u v]
  dsimp only
  unfold factor
  split
  all_goals first
    | exact Pieces.Is.fixed _ _
    | intro _
      norm_num [Env.read,Code.value,Pieces.unit,reals,source,values,orderX,orderY,Code.numeric,
        Wire.numeric,Wire.Vars.rho,Wire.Vars.N,Wire.Pop.prob,Wire.Pop.count,Wire.falling,Site.index]
  all_goals field_simp [u.ne',v.ne']
  all_goals ring_nf
  all_goals field_simp [h₁.ne',h₂.ne']
  all_goals ring

variable {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r)
include hm hr
theorem actual_eq (z : Region) :
    env m r z hm hr = reals (Wire.source m r) (Wire.area m r) z (Wire.safe hm hr) := by
  have eq := Symbolic.target_eq hm hr
  unfold env
  simp only [eq,Symbolic.actual,Symbolic.Point.flip,one_div,reals,Sparse.coefficientsAt]

theorem factor_ok (z : Region) (i : Scalar) :
    (factor i).Is (env m r z hm hr) ((env m r z hm hr).arg i) := by
  rw [actual_eq]
  exact real_ok _ _ _ _ i
theorem regularized (z : Region) (a : Sparse.Expr) (b : Form)
    (eq : finish (rewrite a) = some b) (valid : Valid (env m r z hm hr) b) :
    (env m r z hm hr).read b = Sparse.count (Sparse.coefficientsAt m r z) a :=
  (finished (factor_ok hm hr z) eq valid).trans (rewrite_ok (laws hm hr z) _)
end
end EMCProof.Normal
