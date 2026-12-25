module

public import Vendor.Erdos1020General.Group35CodeShelf
public import Vendor.Erdos1020General.Group26ParamPowers

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/PencilActual.lean -/
section FilePencilActual
/-! Reconstruct the three local weights and both disjoint fields on actual rows. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

variable (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)

include p

theorem positive_b : 0 < (actual m r G H).b := by
  have hm := p.hm
  have hr := p.hr
  exact low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)

theorem restore_T (X : Row n) :
    (actual m r G H).b * (observe m r G H X).z = upperTest m r G H X :=
  mul_div_cancel₀ _ (positive_b p G H).ne'

theorem restore_W (X : Row n) :
    (observe m r G H X).W (actual m r G H) = nested (r-1) H X := by
  rw [Obs.W,restore_T p]
  simp only [observe,actual,Point.A,gapField,upperTest,blend,upWeight]
  ring

theorem restore_D (X : Row n) :
    (observe m r G H X).D0 (actual m r G H) = 1-ind G X := by
  rw [Obs.D0,restore_T p]
  simp only [observe,actual,gapField,upperTest,blend,upWeight]
  ring

theorem restore_x (X : Row n) :
    (actual m r G H).b * (observe m r G H X).x = D r (upperTest m r G H) X := by
  have b : 0 < lowWeight (m+1) r := positive_b p G H
  have e : scaled m r G H =
      fun Y => (lowWeight (m+1) r)⁻¹ * upperTest m r G H Y + 0*ind G Y := by
    funext Y
    unfold scaled
    ring
  change lowWeight (m+1) r * D r (scaled m r G H) X = _
  rw [e,D_add,zero_mul,add_zero,mul_inv_cancel_left₀ b.ne']

theorem restore_U (X : Row n) :
    (observe m r G H X).U (actual m r G H) = slack m r G H X := by
  have hr := p.hr
  apply mul_left_cancel₀ (positive_b p G H).ne'
  rw [Obs.U,mul_add,restore_x p,D_test p.hm (by omega)]
  simp only [actual]
  ring

theorem restore_J (X : Row n) :
    (observe m r G H X).J (actual m r G H) = secondField r H X := by
  have e : gapField r G H = fun Y => 1*ind G Y + (-1)*nested (r-1) H Y := by
    ext Y; unfold gapField; ring
  rw [Obs.J,restore_x p,second_eq p.within.le]
  unfold upperTest blend
  simp only [observe,actual,Point.A,e,upWeight,D_add]
  ring

theorem allowed (o : Pair (m+1) r G H) (ls : LSStatement m r) (X : Row n)
    (hx : X ∈ space r (Fin n)) :
    (observe m r G H X).Allowed (actual m r G H) := by
  have hr := p.hr
  have v := o.lift (by omega : 1 ≤ r) hx
  have g : 0 ≤ (observe m r G H X).v := sub_nonneg.mpr v.2
  refine ⟨by rw [restore_W p]; exact v.1,
    by rw [restore_D p]; exact sub_nonneg.mpr (ind_range G X).2,g,?_ ,?_⟩
  · rw [restore_U p]
    by_cases h : X ∈ G
    · exact mul_nonneg g (o.localizes p.hm (by omega) p.ground ls X h).1
    have e : nested (r-1) H X = 0 := le_antisymm (by simpa [ind,h] using v.2) v.1
    simp [observe,gapField,ind,h,e]
  · rw [restore_J p]
    by_cases h : X ∈ G
    · apply mul_nonneg g
      have l := (o.localizes p.hm (by omega) p.ground ls X h).2.1
      simp only [Point.theta,actual,secondField,mul_div_cancel₀ _
        (rate_pos (show 2 ≤ r by omega) p.within).ne']
      linarith only [l]
    have e : nested (r-1) H X = 0 := le_antisymm (by simpa [ind,h] using v.2) v.1
    simp [observe,gapField,ind,h,e]

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilActual

/- Erdos1020General/PencilObserve.lean -/
section FilePencilObserve
/-! The average of each product in the local calculation is a spectral entry. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

variable (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
include p

theorem ls_first (f : Row n → ℝ) :
    ip r (lin (label m r G H)) f = linearGram r (scaled m r G H) f := by
  have a := p.hr
  rw [gram_right (by omega) p.within,linear p]

theorem ls_disjoint (f : Row n → ℝ) :
    ip r (lin (label m r G H)) (D r f) = linearGram r (scaled m r G H) f := by
  have a := p.hr
  have h : mean r (lin (label m r G H)) = 0 := by
    rw [linear_mean p.within.le,lin,label_zero,mul_zero]
  rw [swap,disjoint_lin (by omega) p.room_all,cov,h,mul_zero,sub_zero,swap,ls_first p]

theorem observes :
    Observes r (observe m r G H) (actual m r G H) (record m r G H) := by
  have hr := p.hr
  let f := scaled m r G H
  let g := gapField r G H
  refine ⟨?_,mean_D p.room_all f,mean_D p.room_all g,?_,gap_mean p.within.le G H,
    ?_,ls_disjoint p G H f,ls_disjoint p G H g,ls_first p G H f,ls_first p G H g,
    rfl,rfl,rfl,swap r f (D r f),swap r g (D r f),?_,swap r g (D r g)⟩
  · change mean r (lin (label m r G H)) = _
    rw [linear_mean p.within.le,lin,label_zero,mul_zero]
  · have u : (space r (Fin n)).Nonempty :=
      powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; exact p.within.le)
    simp only [restore_D p]
    simp only [actual,mean,avg_sub,avg_const u]
  · change ip r (lin (label m r G H)) (lin (label m r G H)) =
      linearGram r (scaled m r G H) (scaled m r G H)
    rw [linearGram,linear p]
  · exact (swap r f (D r g)).trans (D_symmetric (by omega) p.within g f)

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilObserve

/- Erdos1020General/PencilBoundary.lean -/
section FilePencilBoundary
/-! The boundary moment with no deleted-label term, on the whole score line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

theorem moment_hull (hr : 1 ≤ r) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ)
    (x : ℝ) : moment r H c U x =
      (1-x*(1/(r:ℝ)))*moment r H c U 0 + x*(1/(r:ℝ))*moment r H c U r := by
  rw [moment_affine _ _ _ _ x,moment_affine _ _ _ _ (r:ℝ)]
  field_simp
  ring

theorem no_deletion (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) :
    moment r H c U 0 = mean r (fun X => nested (r-1) H X * lin c X * U X) := by
  simp only [moment,JointAvg,zero_mul,sub_zero,avg_mul_right,nested,mean]

variable (p : Frame m r M T)
include p

theorem small_boundary (o : Pair (m+1) r G H) (ls : LSStatement m r) :
    mean (r-1) H * energy m r G H ≤
      moment r H (label m r G H) (slack m r G H) 0 -
        rate n r * mixed m r G H H (label m r G H) := by
  have hr := p.hr
  have hm := p.hm
  have hr' : 2 ≤ r := by omega
  have b := o.ordered hr' p.within (up_nonneg hm hr') (low_pos hm hr').le
    (low_pos (by omega : 2 ≤ m+1) hr').le
  have nn := o.moment_nonneg (U := slack m r G H) (by omega : 1 ≤ r) b
    (fun X hx => (o.localizes hm hr' p.ground ls X hx).1)
  change 0 ≤ moment r H (label m r G H) (slack m r G H) r at nn
  have f := first_identity (G := G) (H := H) hm hr' p.ground
  dsimp only [FirstIdentity] at f
  rw [moment_hull (by omega : 1 ≤ r) H _ _ (1/(m:ℝ))] at f
  have x : 1/(m:ℝ) ≤ 1/2 := x_half hm
  have y : 1/(r:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have t := mul_le_mul x y (by positivity) (by norm_num)
  have w : 0 ≤ 1-1/(m:ℝ)-1/(m:ℝ)*(1/(r:ℝ)) := by linarith only [x,t]
  have u : 0 < 1-1/(m:ℝ)*(1/(r:ℝ)) := by linarith only [t]
  have rel := (div_eq_iff (rate_pos hr' p.within).ne').mp (inverse_rate hm hr' p.ground)
  have e := congrArg (fun z => z * mixed m r G H H (label m r G H)) rel
  apply le_of_mul_le_mul_left _ u
  unfold energy
  linarith only [e,f,mul_nonneg w nn]

theorem boundary_average (G : Family n) (H : Row n → ℝ) :
    mean r (fun X => (observe m r G H X).boundary (actual m r G H)) =
      moment r H (label m r G H) (slack m r G H) 0 -
        rate n r * mixed m r G H H (label m r G H) := by
  rw [no_deletion]
  simp only [Obs.boundary,restore_W p,restore_U p,restore_T p,restore_J p]
  unfold mixed ip dot mean
  rw [div_eq_mul_inv,← avg_mul_right,← avg_mul_left,← avg_sub]
  refine avg_congr fun X _ => ?_
  simp only [actual,observe,Point.A,upWeight]
  ring

theorem actual_boundary (o : Pair (m+1) r G H) (ls : LSStatement m r) :
    (actual m r G H).h * (record m r G H).I.a ≤
      mean r (fun X => (observe m r G H X).boundary (actual m r G H)) := by
  rw [boundary_average p,record_energy p]
  exact small_boundary p o ls

theorem control_bound (o : Pair (m+1) r G H) (ls : LSStatement m r) (a : Control) (cap : ℝ)
    (v : a.Valid (actual m r G H)) (u : 0 < a.slack (actual m r G H) cap) :
    energy m r G H < cap := by
  rw [← record_energy p]
  have c := add_pos_of_pos_of_nonneg zero_lt_one (lo_nonneg r (n-r))
  exact (observes p G H).bound (positive_b p G H) c (allowed p G H o ls)
    (actual_boundary p o ls) (actual_band p o) v u

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilBoundary

/- Erdos1020General/PencilPoint.lean -/
section FilePencilPoint
/-! Scalar parameters for the complete interval between the star and the clique. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

def left (q : Inputs) := q.b*q.y/(1-q.y+q.b*q.y)
def along (q : Inputs) (z : ℝ) := left q + (1-left q)*z

def atScore (q : Inputs) (z : ℝ) : Point :=
  let e := along q z
  let c := q.x*(1-q.y)/(1-2*q.x*q.y)
  { b := q.b, B := q.B, rho := q.x/(1-q.x*q.y), c := c,
    d := c * (q.x*(1-2*q.y)/(1-3*q.x*q.y)), ell := (1-q.y)*(1-q.x*q.y)
    upper := 1-q.B/(1-q.y+q.B*q.y), g := 1-q.b+q.b*e,
    h := (1-q.b)*(1-e), e := e, u := -q.change*(1-e)/q.b }

def star (q : Inputs) :=
  (1+q.x-2*q.x*q.y)*(1-q.y)*(1-q.B*q.x*q.y)^2 /
    ((1+q.x)*(1-q.x*q.y)*(1-q.y+q.b*q.y)^2)

def cap (q : Inputs) := 11/10*star q

theorem left_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    left (exactInputs m r) = eMin (m+1) r := by
  change _ = 1/(r:ℝ)*lowerFail (m+1) r
  rw [lower_fraction (by omega) (by omega)]
  simp only [left,exactInputs,reciprocal]
  ring

theorem left_lt (hm : 2 ≤ m) (hr : 3 ≤ r) : left (exactInputs m r) < 1 := by
  rw [left_eq hm hr,eMin]
  refine lt_of_le_of_lt ?_ (rec_lt (by omega : 2 ≤ r))
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (target_nonneg _ _))

theorem along_eq (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    ∃ z, 0 ≤ z ∧ z ≤ 1 ∧ along (exactInputs m r) z = excess r G H := by
  have hr := p.hr
  have hm := p.hm
  have u := sub_pos.mpr (left_lt hm hr)
  have f : left (exactInputs m r) ≤ excess r G H := by
    rw [left_eq hm hr]
    exact o.edge (by omega) (by omega) p.ground
  have a : excess r G H ≤ 1 := by
    rw [← gap_mean p.within.le]
    exact (o.gap_prob (by omega)).mean_range.2
  refine ⟨(excess r G H - left (exactInputs m r))/(1-left (exactInputs m r)),
    div_nonneg (sub_nonneg.mpr f) u.le, (div_le_one u).mpr (by linarith only [a]),?_⟩
  rw [along,mul_div_cancel₀ _ u.ne',add_sub_cancel]

theorem outside (p : Frame m r M T) :
    let q := exactInputs m r
    rate n r = q.x/(1-q.x*q.y) ∧
    lo r (n-r) = q.x*(1-q.y)/(1-2*q.x*q.y) ∧
    ((r-2:ℕ):ℝ)/(n-r-2:ℕ) = q.x*(1-2*q.y)/(1-3*q.x*q.y) := by
  have hm := p.hm
  have hr := p.hr
  have h : 6 ≤ m*r := by
    simpa using Nat.mul_le_mul hm hr
  have hh : (6:ℝ) ≤ (m:ℝ)*r := by exact_mod_cast h
  have t := (off_size hm (by omega) p.ground).1
  have e : 0 < (m:ℝ) := by positivity
  have f : 0 < (r:ℝ) := by positivity
  have a : 0 < 1-1/(m:ℝ)*(1/(r:ℝ)) := by field_simp; linarith
  have b : 0 < 1-2*(1/(m:ℝ))*(1/(r:ℝ)) := by field_simp; linarith
  have c : 0 < 1-3*(1/(m:ℝ))*(1/(r:ℝ)) := by field_simp; linarith
  have d : 0 < (m:ℝ)*r-1 := by linarith
  have i : 0 < (m:ℝ)*r-1-1 := by linarith
  have j : 0 < (m:ℝ)*r-1-2 := by linarith
  simp only [exactInputs,reciprocal,rate,lo,t,Nat.cast_sub (show 2 ≤ m*r-1 by omega),
    Nat.cast_sub (show 1 ≤ m*r-1 by omega),Nat.cast_sub (show 1 ≤ m*r by omega),
    Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_sub (show 2 ≤ r by omega),Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_mul]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem atScore_eq (p : Frame m r M T) (o : OnLine (m+1) r G H) {z : ℝ}
    (h : along (exactInputs m r) z = excess r G H) :
    atScore (exactInputs m r) z = actual m r G H := by
  have hr := p.hr
  have f : 1 - lowWeight m r/(1-1/(r:ℝ)+lowWeight m r*(1/(r:ℝ))) = target m r := by
    rw [← lower_fraction p.hm (by omega),lowerFail,sub_sub_cancel]
  have e : -(gap m r)*(1-excess r G H)/lowWeight (m+1) r = avgSlack m r G H := by
    rw [o.slack_mean p.within.le,gap,← p.ground]
    ring
  obtain ⟨a,b,c⟩ := outside p
  simp only [atScore,h,actual,hi,a,b,c,o.densities.1,o.densities.2]
  simp only [exactInputs,reciprocal,xParam,f,e,upWeight]

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilPoint

/- Erdos1020General/PencilStar.lean -/
section FilePencilStar
/-! The star variance has a rational expression with three positive denominator factors. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

theorem scalar_star {x y b B : ℝ} (hx : 0 < x) (h : x < 1)
    (hy : 0 < y) (k : y < 1) (hb : 0 < b) :
    let a := 1+x*(1-y)
    let e := b/(1-y+b*y)
    let t := y/((1+x)*(1-y))
    let l := (a-x*y)/(a-x)*((1-y)*e+B*y*e-B*y*e*a)/b
    (a-x)/(a*(a-x*y))*l^2*(1+t) =
      (1+x-2*x*y)*(1-y)*(1-B*x*y)^2/((1+x)*(1-x*y)*(1-y+b*y)^2) := by
  let a := 1+x*(1-y)
  have f : 0 < 1-y := sub_pos.mpr k
  have g : 0 < 1-x*y := sub_pos.mpr ((mul_lt_of_lt_one_right hx k).trans h)
  have e : 0 < a := by unfold a; positivity
  have t : 0 < a-x := by unfold a; linarith only [g]
  have u : 0 < a-x*y := by unfold a; linarith only [g,mul_pos hx f]
  have v : 0 < 1-y+b*y := by positivity
  have w : 1 + y/((1+x)*(1-y)) = a/((1+x)*(1-y)) := by
    unfold a
    field_simp
    ring
  have b1 : (1-y)*(b/(1-y+b*y))+B*y*(b/(1-y+b*y)) - B*y*(b/(1-y+b*y))*a =
      (1-y)*(b/(1-y+b*y))*(1-B*x*y) := by
    unfold a
    ring
  dsimp only
  rw [b1,w]
  change (a-x)/(a*(a-x*y))*((a-x*y)/(a-x)*(_*(b/(1-y+b*y))*(1-B*x*y))/b)^2 *
    (a/((1+x)*(1-y))) = _
  rw [show 1+x-2*x*y = a-x*y by unfold a; ring,show 1-x*y = a-x by unfold a; ring]
  field_simp

theorem star_eq (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    (coordinates (m+1) r G H).vStar = star (exactInputs m r) := by
  have a := p.hm
  have e := p.hr
  have k : 2 ≤ m+1 := by omega
  have l : 2 ≤ r := by omega
  have eq := scalar_star (B := lowWeight m r) (rec_pos (show 1 ≤ m by omega)) (rec_lt a)
    (rec_pos (show 1 ≤ r by omega)) (rec_lt l) (low_pos k l)
  simp only [coordinates,Nat.add_sub_cancel,fail_eq k l,star,exactInputs]
  change _ * (_ * (_ * lowerFail (m+1) r + _ * lowerFail (m+1) r -
    _ * lowerFail (m+1) r * _) / _) ^ 2 * _ = _
  rw [lower_fraction k l]
  exact eq

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilStar

/- Erdos1020General/PencilAffine.lean -/
section FilePencilAffine
/-! Interpolation tools for the affine matrix tests and the cubic price. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def Line (f : ℝ → ℝ) : Prop := ∀ z, f z = (1-z)*f 0 + z*f 1
def Quad (f : ℝ → ℝ) : Prop := ∃ a b c, ∀ z, f z = a+b*z+c*z^2
def Cubic (f : ℝ → ℝ) : Prop := ∃ a b c d, ∀ z, f z = a+b*z+c*z^2+d*z^3

variable {f g : ℝ → ℝ} {z : ℝ}

theorem Line.const (u : ℝ) : Line (fun _ => u) := fun z => by ring
theorem Line.coord : Line (fun u => u) := fun z => by ring
theorem Line.add (p : Line f) (q : Line g) : Line (fun u => f u + g u) :=
  fun z => by dsimp only; rw [p z,q z]; ring
theorem Line.sub (p : Line f) (q : Line g) : Line (fun u => f u - g u) :=
  fun z => by dsimp only; rw [p z,q z]; ring
theorem Line.left (p : Line f) (a : ℝ) : Line (fun u => a*f u) :=
  fun z => by dsimp only; rw [p z]; ring
theorem Line.right (p : Line f) (a : ℝ) : Line (fun u => f u*a) :=
  fun z => by dsimp only; rw [p z]; ring
theorem Line.div (p : Line f) (a : ℝ) : Line (fun u => f u/a) :=
  fun z => by dsimp only; rw [p z]; ring
theorem Line.neg (p : Line f) : Line (fun u => -f u) :=
  fun z => by dsimp only; rw [p z]; ring

theorem Line.nonneg (p : Line f) (a : 0 ≤ f 0) (b : 0 ≤ f 1) (u : 0 ≤ z) (v : z ≤ 1) :
    0 ≤ f z := by
  rw [p z]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr v) a) (mul_nonneg u b)

theorem Line.pos (p : Line f) (a : 0 < f 0) (b : 0 < f 1) (u : 0 ≤ z) (v : z ≤ 1) :
    0 < f z := by
  rcases u.eq_or_lt with h|h
  · rwa [← h]
  rw [p z]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr v) a.le) (mul_pos h b)

theorem Line.mul (p : Line f) (q : Line g) : Quad (fun u => f u*g u) := by
  refine ⟨f 0*g 0,f 0*(g 1-g 0)+g 0*(f 1-f 0),(f 1-f 0)*(g 1-g 0),fun z => ?_⟩
  dsimp only
  rw [p z,q z]
  ring

theorem Line.quad (p : Line f) : Quad f := by
  simpa only [mul_one] using p.mul (Line.const 1)

theorem Quad.add (p : Quad f) (q : Quad g) : Quad (fun u => f u+g u) := by
  obtain ⟨a,b,c,h⟩ := p
  obtain ⟨x,y,t,k⟩ := q
  exact ⟨a+x,b+y,c+t,fun z => by dsimp only; rw [h z,k z]; ring⟩

theorem Quad.sub (p : Quad f) (q : Quad g) : Quad (fun u => f u-g u) := by
  obtain ⟨a,b,c,h⟩ := p
  obtain ⟨x,y,t,k⟩ := q
  exact ⟨a-x,b-y,c-t,fun z => by dsimp only; rw [h z,k z]; ring⟩

theorem Quad.left (p : Quad f) (v : ℝ) : Quad (fun u => v*f u) := by
  obtain ⟨a,b,c,h⟩ := p
  exact ⟨v*a,v*b,v*c,fun z => by dsimp only; rw [h z]; ring⟩

theorem Quad.div (p : Quad f) (v : ℝ) : Quad (fun u => f u/v) := by
  obtain ⟨a,b,c,h⟩ := p
  exact ⟨a/v,b/v,c/v,fun z => by dsimp only; rw [h z]; ring⟩

theorem Line.times (p : Line f) (q : Quad g) : Cubic (fun u => f u*g u) := by
  obtain ⟨a,b,c,h⟩ := q
  exact ⟨f 0*a,f 0*b+(f 1-f 0)*a,f 0*c+(f 1-f 0)*b,(f 1-f 0)*c,fun z => by
    dsimp only
    rw [p z,h z]; ring⟩

theorem Quad.times (p : Quad f) (q : Line g) : Cubic (fun u => f u*g u) := by
  simpa only [mul_comm] using q.times p

theorem Quad.cubic (p : Quad f) : Cubic f := by
  simpa only [one_mul] using (Line.const 1).times p

theorem Cubic.add (p : Cubic f) (q : Cubic g) : Cubic (fun u => f u+g u) := by
  obtain ⟨a,b,c,d,h⟩ := p
  obtain ⟨x,y,t,w,k⟩ := q
  exact ⟨a+x,b+y,c+t,d+w,fun z => by dsimp only; rw [h z,k z]; ring⟩

theorem Cubic.sub (p : Cubic f) (q : Cubic g) : Cubic (fun u => f u-g u) := by
  obtain ⟨a,b,c,d,h⟩ := p
  obtain ⟨x,y,t,w,k⟩ := q
  exact ⟨a-x,b-y,c-t,d-w,fun z => by dsimp only; rw [h z,k z]; ring⟩

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilAffine

/- Erdos1020General/PencilCubic.lean -/
section FilePencilCubic
/-! Recover the cubic from four values and test it on two closed halves. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def blend3 (a b c d z : ℝ) :=
  a*(1-z)^3 + 3*b*z*(1-z)^2 + 3*c*z^2*(1-z) + d*z^3

def coefficients (a b c d : ℝ) :=
  let i := 27*b-8*a-d
  let j := 27*c-a-8*d
  let u := (2*i-j)/18
  let v := (2*j-i)/18
  (a,(a+u)/2,(a+2*u+v)/4,(a+3*(u+v)+d)/8,(d+2*v+u)/4,(d+v)/2,d)

def passes (a b c d : ℝ) : Prop :=
  let (p,q,s,t,u,v,w) := coefficients a b c d
  0 < p ∧ 0 < q ∧ 0 < s ∧ 0 < t ∧ 0 < u ∧ 0 < v ∧ 0 < w

theorem blend3_pos {a b c d z : ℝ} (p : 0 < a) (q : 0 < b) (s : 0 < c) (t : 0 < d)
    (u : 0 ≤ z) (v : z ≤ 1) : 0 < blend3 a b c d z := by
  rcases u.eq_or_lt with rfl|u
  · simpa [blend3] using p
  have e := sub_nonneg.mpr v
  unfold blend3
  positivity

theorem Cubic.halves {f : ℝ → ℝ} (h : Cubic f) (z : ℝ) :
    let (a,b,c,d,e,g,i) := coefficients (f 0) (f (1/3)) (f (2/3)) (f 1)
    f z = blend3 a b c d (2*z) ∧ f z = blend3 d e g i (2*z-1) := by
  obtain ⟨a,b,c,d,p⟩ := h
  simp only [p,coefficients,blend3]
  constructor <;> ring

theorem Cubic.pos {f : ℝ → ℝ} (h : Cubic f) {z : ℝ} (u : 0 ≤ z) (v : z ≤ 1)
    (p : passes (f 0) (f (1/3)) (f (2/3)) (f 1)) : 0 < f z := by
  have d := h.halves z
  unfold passes at p
  generalize coefficients (f 0) (f (1/3)) (f (2/3)) (f 1) = c at p d
  rcases c with ⟨a,b,c,d',e,g,i⟩
  obtain ⟨w,x,y,t,h₁,h₂,h₃⟩ := p
  obtain ⟨l,r⟩ := d
  rcases le_total (2*z) 1 with ll|rr
  · rw [l]
    exact blend3_pos w x y t (by linarith) ll
  rw [r]
  exact blend3_pos t h₁ h₂ h₃ (by linarith) (by linarith)

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilCubic

/- Erdos1020General/PencilTable.lean -/
section FilePencilTable
/-! Sixty integer parameters give affine controls on the entire score line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

def entry (q : Inputs) (z a b c d : ℝ) :=
  (a+2*q.x*b+3*q.y*c+along q z*d)/2000

def rangeEntry (q : Inputs) (z a b c u v w : ℝ) :=
  let lo := (a+2*q.x*b+3*q.y*c)/2000
  let hi := (u+2*q.x*v+3*q.y*w)/2000
  lo+z*(hi-lo)

def table (q : Inputs) (z : ℝ) : Control where
  l := entry q z 735 202 (-1105) 6284
  t := entry q z 271 173 1078 (-6365)
  w := entry q z (-105) (-146) 323 (-338)
  p := ⟨entry q z 726 (-18) (-980) 6446,
    entry q z 115 (-240) (-245) 334,entry q z 133 636 68 (-90)⟩
  j := entry q z 1344 730 (-2) (-52)
  k := entry q z 125 (-124) (-206) 119
  f := entry q z 1349 230 100 330
  g := entry q z 25 (-741) 116 (-10)
  beta := entry q z 1779 1114 219 317
  gamma := entry q z 1 2735 0 0
  cd := rangeEntry q z 3627 194 245 4411 821 131
  cv := rangeEntry q z 37 264 (-22) 10 382 1

structure SymLine (p : ℝ → Sym) : Prop where
  a : Line (fun z => (p z).a)
  b : Line (fun z => (p z).b)
  c : Line (fun z => (p z).c)

structure BlockLine (b : ℝ → Block) : Prop where
  p : SymLine (fun z => (b z).p)
  i : Line (fun z => (b z).i)
  j : Line (fun z => (b z).j)
  f : Line (fun z => (b z).f)
  g : Line (fun z => (b z).g)
  h : SymLine (fun z => (b z).h)

structure ControlLine (a : ℝ → Control) : Prop where
  l : Line (fun z => (a z).l)
  t : Line (fun z => (a z).t)
  w : Line (fun z => (a z).w)
  p : SymLine (fun z => (a z).p)
  j : Line (fun z => (a z).j)
  k : Line (fun z => (a z).k)
  f : Line (fun z => (a z).f)
  g : Line (fun z => (a z).g)
  beta : Line (fun z => (a z).beta)
  gamma : Line (fun z => (a z).gamma)
  cd : Line (fun z => (a z).cd)
  cv : Line (fun z => (a z).cv)

theorem score_line (q : Inputs) : Line (along q) :=
  (Line.const _).add (Line.coord.left _)

theorem entry_line (q : Inputs) (a b c d : ℝ) : Line (fun z => entry q z a b c d) :=
  ((Line.const _).add ((score_line q).right d)).div _

theorem range_line (q : Inputs) (a b c u v w : ℝ) :
    Line (fun z => rangeEntry q z a b c u v w) :=
  (Line.const _).add (Line.coord.right _)

theorem table_line (q : Inputs) : ControlLine (table q) := by
  constructor
  all_goals simp only [table]
  all_goals first | apply entry_line | apply range_line | constructor <;> apply entry_line

theorem SymLine.charge {p : ℝ → Sym} (h : SymLine p) (b : Sym) :
    Line (fun z => (p z).charge b) :=
  ((h.a.right _).add ((h.b.left 2).right _)).add (h.c.right _)

theorem SymLine.quad {p : ℝ → Sym} (h : SymLine p) (x y : ℝ) :
    Line (fun z => (p z).quad x y) :=
  ((h.a.right _).add (((h.b.left 2).right x).right y)).add (h.c.right _)

theorem BlockLine.quad {b : ℝ → Block} (h : BlockLine b) (x y l u : ℝ) :
    Line (fun z => (b z).quad x y l u) :=
  ((h.p.quad x y).add (((((h.i.right x).add (h.j.right y)).right l).add
    (((h.f.right x).add (h.g.right y)).right u)).left 2)).add (h.h.quad l u)

theorem SymLine.pays {p : ℝ → Sym} (h : SymLine p) {z : ℝ} (u : 0 ≤ z) (v : z ≤ 1)
    (a : (p 0).Pays) (b : (p 1).Pays) : (p z).Pays :=
  fun t e => (h.charge t).nonneg (a t e) (b t e) u v

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilTable

/- Erdos1020General/PencilAlong.lean -/
section FilePencilAlong
/-! It suffices to check the matrix signs at the two ends of the line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

theorem upper_line (q : Inputs) : Line (fun z => (atScore q z).g) :=
  (Line.const _).add ((score_line q).left _)

theorem lower_line (q : Inputs) : Line (fun z => (atScore q z).h) :=
  ((Line.const 1).sub (score_line q)).left _

theorem offset_line (q : Inputs) : Line (fun z => (atScore q z).u) :=
  (((Line.const 1).sub (score_line q)).left _).div _

theorem theta_line (q : Inputs) : Line (fun z => (atScore q z).theta) :=
  (Line.const _).sub (lower_line q)

theorem SymLine.combine {f g : ℝ → Sym} (h : SymLine f) (k : SymLine g) (u v : ℝ) :
    SymLine (fun z => Sym.combine u (f z) v (g z)) :=
  ⟨(h.a.left _).add (k.a.left _), (h.b.left _).add (k.b.left _),
    (h.c.left _).add (k.c.left _)⟩

namespace ControlLine

variable {a : ℝ → Control} (h : ControlLine a) (q : Inputs)
include h

theorem Z : SymLine (fun z => (a z).Z (atScore q z)) where
  a := h.f.left (-2*q.b)
  b := (h.p.b.left (-(1-(atScore q 0).c))).sub
    (((h.w.add h.k).sub (h.j.left q.B)).div (1+(atScore q 0).c))
  c := h.p.c.left (-(1-(atScore q 0).c))

theorem lower : SymLine (fun z => (a z).mCost (atScore q z)) :=
  h.p.combine (h.Z q) ((atScore q 0).c-(atScore q 0).d) (-1)

theorem r0 : Line (fun z => (a z).r0 (atScore q z)) :=
  ((((h.Z q).b.add (h.f.left q.B)).add (h.g.left q.b))).sub
    ((h.beta.add (h.gamma.left ((atScore q 0).rho*q.b))).div 2)

theorem r1 : Line (fun z => (a z).r1 (atScore q z)) :=
  (h.g.left q.B).add (((h.gamma.left ((atScore q 0).rho*(1-q.B))).add (h.Z q).c).div 2)

theorem W : BlockLine (fun z => (a z).W (atScore q z)) where
  p := h.p
  i := h.t.sub (Line.const ((1+(atScore q 0).rho*q.B)/2))
  j := h.w.add (Line.const ((atScore q 0).rho*(1-q.B)*q.B/q.b/2))
  f := Line.const _
  g := Line.const _
  h := ⟨h.l,Line.const _,Line.const _⟩

theorem D0 : BlockLine (fun z => (a z).D0 (atScore q z)) where
  p := h.p
  i := h.t.add (Line.const ((atScore q 0).rho*(1-q.B)/2))
  j := h.w.sub (Line.const ((atScore q 0).rho*(1-q.B)^2/q.b/2))
  f := h.f
  g := h.g
  h := ⟨h.l,h.j.add ((offset_line q).div 2),h.cd⟩

theorem V : BlockLine (fun z => (a z).V (atScore q z)) where
  p := h.p
  i := h.t
  j := h.w
  f := h.r0 q
  g := h.r1 q
  h := ⟨h.l,h.k.add ((offset_line q).div 2),h.cv⟩

theorem eta : Line (fun z => (a z).eta (atScore q z)) :=
  ((((lower_line q).sub h.l).sub (h.p.a.left (1-(atScore q 0).c^2))).sub ((h.Z q).a.left (1+(atScore q 0).c))).sub
    ((h.t.sub (h.j.left q.b)).left 2)

theorem extend {z : ℝ} (u : 0 ≤ z) (v : z ≤ 1) (l : (a 0).Valid (atScore q 0))
    (r : (a 1).Valid (atScore q 1)) : (a z).Valid (atScore q z) where
  P := h.p.pays u v l.P r.P
  lower := (h.lower q).pays u v l.lower r.lower
  shared x y t := ((h.W q).quad x y t 0).nonneg (l.shared x y t) (r.shared x y t) u v
  miss x y t := ((h.D0 q).quad x y t 1).nonneg (l.miss x y t) (r.miss x y t) u v
  extra x y t := ((h.V q).quad x y t 1).nonneg (l.extra x y t) (r.extra x y t) u v
  beta := h.beta.nonneg l.beta r.beta u v
  gamma := h.gamma.nonneg l.gamma r.gamma u v
  eta := (h.eta q).pos l.eta r.eta u v

end ControlLine

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilAlong

/- Erdos1020General/PencilPrice.lean -/
section FilePencilPrice
/-! The covariance is quadratic, hence the final scalar expression is cubic. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

structure SymQuad (f : ℝ → Sym) : Prop where
  a : Quad (fun z => (f z).a)
  b : Quad (fun z => (f z).b)
  c : Quad (fun z => (f z).c)

theorem SymLine.product {f g : ℝ → Sym} (h : SymLine f) (p : SymQuad g) :
    Cubic (fun z => (f z).charge (g z)) :=
  ((h.a.times p.a).add ((h.b.left 2).times p.b)).add (h.c.times p.c)

theorem cov_quad (q : Inputs) : SymQuad (fun z => (atScore q z).C) := by
  have g := upper_line q
  have h := lower_line q
  have a := (Line.const 1).sub g
  have f := g.mul a
  have t := h.mul a
  have w := (h.left (atScore q 0).ell).mul ((Line.const 1).sub h)
  let A := 1-q.B
  exact ⟨(((f.left (A^2)).add (t.left (2*A*q.B))).add (w.left (q.B^2))).div (q.b^2),
    (((f.sub t).left A).add ((t.sub w).left q.B)).div q.b,(f.sub (t.left 2)).add w⟩

namespace ControlLine
variable {a : ℝ → Control} (h : ControlLine a) (q : Inputs)
include h

theorem fixed : Cubic (fun z => (a z).fixed (atScore q z)) := by
  have g := (Line.const 1).sub (upper_line q)
  have e := score_line q
  exact ((((g.mul h.cd).add (e.mul h.cv)).cubic.add
    ((h.beta.mul (offset_line q)).times e))).add ((h.gamma.mul (theta_line q)).times e)

theorem cost :
    SymLine (fun z => Spectra.returnC (atScore q z).c (a z).p ((a z).Z (atScore q z))) :=
  h.p.combine (h.Z q) ((atScore q 0).c^2) (-(atScore q 0).c)

theorem psi : Cubic (fun z => (a z).psi (atScore q z)) :=
  ((h.cost q).product (cov_quad q)).add (h.fixed q)

theorem slack : Cubic (fun z => (a z).slack (atScore q z) (cap q)) :=
  ((h.eta q).left (cap q)).quad.cubic.sub (h.psi q)
end ControlLine

def priceTest (q : Inputs) (z : ℝ) := (table q z).slack (atScore q z) (cap q)

structure Signs (q : Inputs) : Prop where
  lo : (table q 0).Strict (atScore q 0)
  hi : (table q 1).Strict (atScore q 1)
  gap : passes (priceTest q 0) (priceTest q (1/3)) (priceTest q (2/3)) (priceTest q 1)

theorem Signs.valid {q : Inputs} (w : Signs q) {z : ℝ} (u : 0 ≤ z) (v : z ≤ 1) :
    (table q z).Valid (atScore q z) ∧ 0 < priceTest q z :=
  ⟨(table_line q).extend q u v w.lo.valid w.hi.valid,
    ((table_line q).slack q).pos u v w.gap⟩

theorem verified_point (p : Frame m r M T) (o : OnLine (m+1) r G H) (ls : LSStatement m r)
    (w : Signs (exactInputs m r)) :
    energy m r G H < 11/10 * (coordinates (m+1) r G H).vStar := by
  obtain ⟨z,u,v,t⟩ := along_eq p o
  have l := w.valid u v
  unfold priceTest at l
  rw [atScore_eq p o t] at l
  rw [star_eq p]
  exact control_bound p o.toPair ls _ _ l.1 l.2

def AllSigns := ∀ m r, 2 ≤ m → 3 ≤ r → Signs (exactInputs m r)

theorem AllSigns.threshold (w : AllSigns) : Threshold := by
  intro n m r M T G H p o ls
  exact verified_point p o ls (w m r p.hm p.hr)

end Erdos1020.Slice.Traces.Pencil
end
end FilePencilPrice

/- Erdos1020General/PencilOps.lean -/
section FilePencilOps
/-! A single arithmetic program for exact fractions and bounds on an entire strip. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

class Arithmetic (α : Type) where
  number : ℕ → α
  plus : α → α → α
  minus : α → α → α
  times : α → α → α
  ratio : α → α → α
  opposite : α → α
  square : α → α

namespace Arithmetic
variable {α : Type} [Arithmetic α]

scoped instance (n : ℕ) : OfNat α n := ⟨number n⟩
scoped instance : Add α := ⟨plus⟩
scoped instance : Sub α := ⟨minus⟩
scoped instance : Mul α := ⟨times⟩
scoped instance : Div α := ⟨ratio⟩
scoped instance : Neg α := ⟨opposite⟩

end Arithmetic

structure Data (α : Type) where
  x : α
  y : α
  b : α
  B : α
  change : α

def Data.map {α β : Type} (f : α → β) (q : Data α) : Data β :=
  ⟨f q.x,f q.y,f q.b,f q.B,f q.change⟩

noncomputable def realNumber : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => ((n+2:ℕ) : ℝ)

@[instance_reducible] noncomputable def reals : Arithmetic ℝ where
  number := realNumber
  plus := (· + ·)
  minus := (· - ·)
  times := (· * ·)
  ratio := (· / ·)
  opposite := (- ·)
  square := (· ^ 2)

theorem realNumber_eq (n : ℕ) : realNumber n = (n:ℝ) := by
  match n with
  | 0 | 1 => simp [realNumber]
  | _+2 => rfl

structure Sound {α : Type} [A : Arithmetic α] (R : α → ℝ → Prop) : Prop where
  number : ∀ i, R (A.number i) (realNumber i)
  plus : ∀ {a b x y}, R a x → R b y → R (A.plus a b) (x+y)
  minus : ∀ {a b x y}, R a x → R b y → R (A.minus a b) (x-y)
  times : ∀ {a b x y}, R a x → R b y → R (A.times a b) (x*y)
  ratio : ∀ {a b x y}, R a x → R b y → R (A.ratio a b) (x/y)
  opposite : ∀ {a x}, R a x → R (A.opposite a) (-x)
  square : ∀ {a x}, R a x → R (A.square a) (x^2)

structure Link {α : Type} (R : α → ℝ → Prop) where
  code : α
  value : ℝ
  yes : R code value

namespace Link
variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop}

@[instance_reducible] noncomputable def via (s : Sound R) : Arithmetic (Link R) where
  number i := ⟨_,_,s.number i⟩
  plus a b := ⟨_,_,s.plus a.yes b.yes⟩
  minus a b := ⟨_,_,s.minus a.yes b.yes⟩
  times a b := ⟨_,_,s.times a.yes b.yes⟩
  ratio a b := ⟨_,_,s.ratio a.yes b.yes⟩
  opposite a := ⟨_,_,s.opposite a.yes⟩
  square a := ⟨_,_,s.square a.yes⟩

end Link

structure Related {α : Type} (R : α → ℝ → Prop) (q : Data α) (s : Data ℝ) : Prop where
  x : R q.x s.x
  y : R q.y s.y
  b : R q.b s.b
  B : R q.B s.B
  change : R q.change s.change

def Related.link {α : Type} {R : α → ℝ → Prop} {q : Data α} {s : Data ℝ}
    (h : Related R q s) : Data (Link R) :=
  ⟨⟨_,_,h.x⟩,⟨_,_,h.y⟩,⟨_,_,h.b⟩,⟨_,_,h.B⟩,⟨_,_,h.change⟩⟩

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilOps

/- Erdos1020General/PencilJet.lean -/
section FilePencilJet
/-! Arithmetic for a parameter on a closed interval and a bounded last coefficient. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Arithmetic

/-- An iterated decomposition into a constant term and a multiple of t.
The last coefficient bounds the entire remainder. -/
def Jet (α : Type) : ℕ → Type
  | 0 => α
  | n+1 => α × Jet α n

namespace Jet

variable {α : Type} [A : Arithmetic α]

def const (a : α) : (n : ℕ) → Jet α n
  | 0 => a
  | n+1 => (a,const (A.number 0) n)

def map (f : α → α) : (n : ℕ) → Jet α n → Jet α n
  | 0,a => f a
  | n+1,(a,v) => (f a,map f n v)

def zip (f : α → α → α) : (n : ℕ) → Jet α n → Jet α n → Jet α n
  | 0,a,b => f a b
  | n+1,(a,v),(b,w) => (f a b,zip f n v w)

def eval (u : α) : (n : ℕ) → Jet α n → α
  | 0,a => a
  | n+1,(a,v) => A.plus a (A.times u (eval u n v))

def cut (u : α) : (n : ℕ) → Jet α (n+1) → Jet α n
  | 0,(a,v) => A.plus a (A.times u v)
  | n+1,(a,v) => (a,cut u n v)

def prod (u : α) : (n : ℕ) → Jet α n → Jet α n → Jet α n
  | 0,a,b => A.times a b
  | n+1,(a,v),(b,w) =>
    (A.times a b, zip A.plus n (map (A.times a) n w) (prod u n v (cut u n (b,w))))

def quot (u : α) : (n : ℕ) → Jet α n → Jet α n → Jet α n
  | 0,a,b => A.ratio a b
  | n+1,(a,v),(b,w) =>
    let c := A.ratio a b
    (c,quot u n (zip A.minus n v (map (A.times c) n w)) (cut u n (b,w)))

@[instance_reducible] def ops (u : α) (n : ℕ) : Arithmetic (Jet α n) where
  number i := const (A.number i) n
  plus := zip A.plus n
  minus := zip A.minus n
  times := prod u n
  ratio := quot u n
  opposite := map A.opposite n
  square a := prod u n a a

def captures (R : α → ℝ → Prop) (t : ℝ) : (n : ℕ) → Jet α n → ℝ → Prop
  | 0,a,x => R a x
  | n+1,(a,v),x => ∃ c d, R a c ∧ captures R t n v d ∧ x = c+t*d

omit [Arithmetic α] in
theorem cons {R : α → ℝ → Prop} {t : ℝ} {n : ℕ} {a : α} {v : Jet α n} {x y : ℝ}
    (h : R a x) (g : captures R t n v y) : captures R t (n+1) (a,v) (x+t*y) :=
  by rw [captures]; exact ⟨x,y,h,g,rfl⟩

end Jet
end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilJet

/- Erdos1020General/PencilProduct.lean -/
section FilePencilProduct
/-! Horner evaluation, removal of a degree and the multiplication rule. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

namespace Jet

variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop} {t : ℝ} {u : α}
variable {n : ℕ} {a b : Jet α n} {x y : ℝ}

theorem exact_const (s : Sound R) {v : α} (e : R v x) (t : ℝ) (n : ℕ) :
    captures R t n (const v n) x := by
  induction n generalizing v x with
  | zero => exact e
  | succ n ih =>
    have h : R (A.number 0) 0 := s.number 0
    exact ⟨x,0,e,ih h,by ring⟩

omit A in
theorem exact_map {p : α → α} {f : ℝ → ℝ}
    (h : ∀ {i a}, R i a → R (p i) (f a)) (e : ∀ i j, f (i+t*j) = f i+t*f j)
    (b : captures R t n a x) : captures R t n (map p n a) (f x) := by
  induction n generalizing x with
  | zero => exact h b
  | succ n ih =>
    rcases a with ⟨v,w⟩
    obtain ⟨i,j,k,l,rfl⟩ := b
    exact ⟨f i,f j,h k,ih l,e i j⟩

omit A in
theorem exact_zip {p : α → α → α} {f : ℝ → ℝ → ℝ}
    (h : ∀ {i j a b}, R i a → R j b → R (p i j) (f a b))
    (e : ∀ i j v w, f (i+t*j) (v+t*w) = f i v+t*f j w)
    (l : captures R t n a x) (r : captures R t n b y) :
    captures R t n (zip p n a b) (f x y) := by
  induction n generalizing x y with
  | zero => exact h l r
  | succ n ih =>
    rcases a with ⟨a₀,a₁⟩
    rcases b with ⟨c,d⟩
    obtain ⟨i,j,hi,hj,rfl⟩ := l
    obtain ⟨v,w,hv,hw,rfl⟩ := r
    exact ⟨f i v,f j w,h hi hv,ih hj hw,e i j v w⟩

theorem exact_scale (s : Sound R) {v : α} (e : R v x) (h : captures R t n a y) :
    captures R t n (map (A.times v) n a) (x*y) :=
  exact_map (f := (x*·)) (fun k => s.times e k) (fun _ _ => by ring) h

theorem exact_add (s : Sound R) (h : captures R t n a x) (e : captures R t n b y) :
    captures R t n (zip A.plus n a b) (x+y) :=
  exact_zip (f := (· + ·)) s.plus (fun _ _ _ _ => by ring) h e

theorem exact_sub (s : Sound R) (h : captures R t n a x) (e : captures R t n b y) :
    captures R t n (zip A.minus n a b) (x-y) :=
  exact_zip (f := (· - ·)) s.minus (fun _ _ _ _ => by ring) h e

theorem exact_eval (s : Sound R) (f : R u t) (h : captures R t n a x) :
    R (eval u n a) x := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rcases a with ⟨v,w⟩
    obtain ⟨i,j,k,l,rfl⟩ := h
    exact s.plus k (s.times f (ih l))

theorem exact_cut (s : Sound R) (f : R u t) {v : Jet α (n+1)}
    (h : captures R t (n+1) v x) : captures R t n (cut u n v) x := by
  induction n generalizing x with
  | zero =>
    rcases v with ⟨v,w⟩
    exact exact_eval s f h
  | succ n ih =>
    rcases v with ⟨v,w⟩
    obtain ⟨i,j,k,l,rfl⟩ := h
    exact ⟨i,j,k,ih l,rfl⟩

theorem exact_prod (s : Sound R) (f : R u t)
    (l : captures R t n a x) (r : captures R t n b y) :
    captures R t n (prod u n a b) (x*y) := by
  induction n generalizing x y with
  | zero => exact s.times l r
  | succ n ih =>
    rcases a with ⟨v,w⟩
    rcases b with ⟨c,d⟩
    obtain ⟨i,j,hi,hj,rfl⟩ := l
    obtain ⟨k,g,hk,hg,rfl⟩ := r
    exact ⟨i*k,i*g+j*(k+t*g),s.times hi hk,exact_add s (exact_scale s hi hg)
      (ih hj (exact_cut s f (cons hk hg))),by ring⟩

end Jet

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilProduct

/- Erdos1020General/PencilDivide.lean -/
section FilePencilDivide
/-! Division by a varying parameter with explicit treatment of a possible zero divisor. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

/-- A quotient with a zero divisor must allow any result. This condition
prevents an uncertain denominator from passing the final positivity test. -/
structure Closed {α : Type} [A : Arithmetic α] (R : α → ℝ → Prop) : Prop extends Sound R where
  divide : ∀ {a b x y z}, R a x → R b y → (y ≠ 0 → z = x/y) → R (A.ratio a b) z

theorem scalar_divide (x u y v z t : ℝ)
    (e : y+t*v ≠ 0 → z = (x+t*u)/(y+t*v)) :
    ∃ c d w, (y ≠ 0 → c = x/y) ∧ (y ≠ 0 → d = x/y) ∧
      (y+t*v ≠ 0 → w = (u-d*v)/(y+t*v)) ∧ z = c+t*w := by
  by_cases a : y+t*v = 0
  · by_cases s : t = 0
    · have h : y = 0 := by simpa [s] using a
      exact ⟨z,z,0,by simp [h],by simp [h],fun h => False.elim (h a),by ring⟩
    exact ⟨x/y,x/y,(z-x/y)/t,fun _ => rfl,fun _ => rfl,
      fun h => False.elim (h a),by rw [mul_div_cancel₀ _ s]; ring⟩
  by_cases b : y = 0
  · have h : v ≠ 0 := fun p => a (by simp [b,p])
    exact ⟨z,u/v,0,by simp [b],by simp [b],
      fun _ => by rw [div_mul_cancel₀ _ h,sub_self,zero_div],by ring⟩
  refine ⟨x/y,x/y,(u-x/y*v)/(y+t*v),fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  rw [e a]
  field_simp
  ring

namespace Jet

variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop} {t : ℝ} {u : α}
variable {n : ℕ} {a b : Jet α n} {x y : ℝ}

theorem exact_quot (s : Closed R) (f : R u t) {z : ℝ}
    (l : captures R t n a x) (r : captures R t n b y) (e : y ≠ 0 → z = x/y) :
    captures R t n (quot u n a b) z := by
  induction n generalizing x y z with
  | zero => exact s.divide l r e
  | succ n ih =>
    rcases a with ⟨v,w⟩
    rcases b with ⟨c,d⟩
    obtain ⟨i,j,hi,hj,rfl⟩ := l
    obtain ⟨k,g,hk,hg,rfl⟩ := r
    obtain ⟨l,m,r,hl,hm,hr,hz⟩ := scalar_divide i j k g z t e
    exact ⟨l,r,s.divide hi hk hl,
      ih (exact_sub s.toSound hj (exact_scale s.toSound (s.divide hi hk hm) hg))
        (exact_cut s.toSound f (cons hk hg)) hr,hz⟩

theorem closed (s : Closed R) (f : R u t) (n : ℕ) :
    @Closed (Jet α n) (ops u n) (captures R t n) := by
  let _ : Arithmetic (Jet α n) := ops u n
  exact {
    number := fun i => exact_const s.toSound (s.number i) _ _
    plus := exact_add s.toSound
    minus := exact_sub s.toSound
    times := exact_prod s.toSound f
    ratio := fun l r => exact_quot s f l r (fun _ => rfl)
    opposite := fun h => exact_map (f := Neg.neg) s.opposite (fun _ _ => by ring) h
    square := fun h => by rw [sq]; exact exact_prod s.toSound f h h
    divide := exact_quot s f }

end Jet

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilDivide

/- Erdos1020General/PencilBall.lean -/
section FilePencilBall
/-! Fixed precision bounds with a natural number on each side of the signed center. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

structure Ball where
  l : ℕ
  r : ℕ
  e : ℕ
  ok : Bool

namespace Ball
def unit : ℕ := 79228162514264337593543950336
def one (n : ℕ) : Ball := ⟨unit*n,0,0,true⟩
def span : Ball := ⟨0,0,unit,true⟩
def add (a b : Ball) : Ball := ⟨a.l+b.l,a.r+b.r,a.e+b.e,a.ok && b.ok⟩
def neg (a : Ball) : Ball := ⟨a.r,a.l,a.e,a.ok⟩
def sub (a b : Ball) : Ball := add a (neg b)
def gap (x y : ℕ) := x-y+(y-x)
def mul (a b : Ball) : Ball :=
  let v := a.l*b.l + a.r*b.r
  let w := a.l*b.r + a.r*b.l
  let e := a.e*(gap b.l b.r+b.e) + gap a.l a.r*b.e
  ⟨v/unit,w/unit,e/unit+2,a.ok && b.ok⟩
def div (a b : Ball) : Ball :=
  let d := b.l-b.r
  let l := unit*a.l/d
  let r := unit*a.r/d
  let e := unit*a.e + gap l r*b.e + d
  ⟨l,r,e/(d-b.e)+1,a.ok && b.ok && decide (b.e < d)⟩

instance : Arithmetic Ball := ⟨one,add,sub,mul,div,neg,fun a => mul a a⟩
def pos (a : Ball) := a.ok && decide (a.e+a.r < a.l)

noncomputable def center (a : Ball) : ℝ := (a.l:ℝ)-a.r
def Fits (a : Ball) (x : ℝ) : Prop := a.ok = true → |unit*x-a.center| ≤ a.e

theorem scale : (unit:ℝ) = 2^96 := by norm_num [unit]
theorem unit_pos : 0 < (unit:ℝ) := by rw [scale]; positivity

theorem abs_gap (x y : ℕ) : (gap x y : ℝ) = |(x:ℝ)-y| := by
  rcases Nat.le_total x y with h|h
  · rw [gap,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [gap,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem floor_bounds (a d : ℕ) (h : 0 < d) :
    0 ≤ (a:ℝ)-d*((a/d:ℕ):ℝ) ∧ (a:ℝ)-d*((a/d:ℕ):ℝ) ≤ d := by
  have t : a % d + d*(a/d) = a := Nat.mod_add_div a d
  have e : (a:ℝ)-d*((a/d:ℕ):ℝ) = ((a%d:ℕ):ℝ) := by
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast t.symm)
  rw [e]
  exact ⟨by positivity,by exact_mod_cast (Nat.mod_lt a h).le⟩

theorem upper (a d : ℕ) (h : 0 < d) : (a:ℝ) ≤ d*((a/d+1:ℕ):ℝ) := by
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [(floor_bounds a d h).2]

theorem rounding (a b d : ℕ) (h : 0 < d) :
    |((a:ℝ)-b) - d*(((a/d:ℕ):ℝ)-((b/d:ℕ):ℝ))| ≤ d := by
  have p := floor_bounds a d h
  have q := floor_bounds b d h
  rw [abs_le]
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

variable {a b : Ball} {x y : ℝ}

theorem one_fits (n : ℕ) : (one n).Fits (n:ℝ) := by simp [one,Fits,center]

theorem span_fits (h : |x| ≤ 1) : span.Fits x := by
  intro _
  simpa only [span,center,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos unit_pos] using
    (mul_le_of_le_one_right unit_pos.le h)

theorem Fits.add (u : a.Fits x) (v : b.Fits y) : (a.add b).Fits (x+y) := by
  intro e
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp e
  have eq : (a.add b).center = a.center+b.center := by
    simp only [center,Ball.add,Nat.cast_add]
    ring
  rw [eq,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (u i) (v j)).trans_eq (Nat.cast_add _ _).symm)

theorem Fits.neg (u : a.Fits x) : a.neg.Fits (-x) := by
  intro i
  have e : a.neg.center = -a.center := by simp [center,Ball.neg]
  rw [e,mul_neg,neg_sub_neg,abs_sub_comm]
  exact u i

theorem Fits.sub (u : a.Fits x) (v : b.Fits y) : (a.sub b).Fits (x-y) := by
  rw [sub_eq_add_neg]
  exact u.add v.neg

theorem Fits.strict (u : a.Fits x) (v : a.pos = true) : 0 < x := by
  simp only [pos,Bool.and_eq_true,decide_eq_true_eq] at v
  have e := (abs_le.mp (u v.1)).1
  have f : (a.e:ℝ)+a.r < a.l := by exact_mod_cast v.2
  unfold center at e
  exact pos_of_mul_pos_right (show 0 < unit*x by linarith only [e,f]) unit_pos.le

end Ball

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilBall

/- Erdos1020General/PencilProgram.lean -/
section FilePencilProgram
/-! A formula over abstract arithmetic with two 12-entry lists and seven Bernstein coefficients. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open scoped Arithmetic
open Arithmetic
variable {α : Type} [Arithmetic α]

def pivot (a b c l i j f g k h : α) : α × α :=
  let d := a*c-square b
  let diag := fun x y => c*square x+2*(-b)*x*y+a*square y
  let cross := c*i*f+(-b)*(i*g+j*f)+a*j*g
  (d*l-diag i j,d*(l*h-square k)-h*diag i j-l*diag f g+2*k*cross+square (i*g-j*f))

def step (q : Data α) (z : α) : List α × α :=
  let x := q.x
  let y := q.y
  let b := q.b
  let B := q.B
  let A := 1-B
  let rho := x/(1-x*y)
  let c := x*(1-y)/(1-2*x*y)
  let d := c*(x*(1-2*y)/(1-3*x*y))
  let ell := (1-y)*(1-x*y)
  let e₀ := b*y/(1-y+b*y)
  let e := e₀+(1-e₀)*z
  let u := -q.change*(1-e)/b
  let h := (1-b)*(1-e)
  let g := 1-b+b*e
  let θ := 1-B/(1-y+B*y)-h
  let entry := fun (f i j k : α) => (f+2*x*i+3*y*j+e*k)/2000
  let fixed := fun (f i j : α) => (f+2*x*i+3*y*j)/2000
  let l := entry 735 202 (-1105) 6284
  let t := entry 271 173 1078 (-6365)
  let w := entry (-105) (-146) 323 (-338)
  let a := entry 726 (-18) (-980) 6446
  let v := entry 115 (-240) (-245) 334
  let o := entry 133 636 68 (-90)
  let j := entry 1344 730 (-2) (-52)
  let k := entry 125 (-124) (-206) 119
  let F := entry 1349 230 100 330
  let G := entry 25 (-741) 116 (-10)
  let β := entry 1779 1114 219 317
  let γ := entry 1 2735 0 0
  let c₀ := fixed 3627 194 245
  let f₀ := fixed 37 264 (-22)
  let cd := c₀+z*(fixed 4411 821 131-c₀)
  let cv := f₀+z*(fixed 10 382 1-f₀)
  let Z₁ := -2*b*F
  let Z₂ := -(1-c)*v-(w+k-B*j)/(1+c)
  let Z₃ := -(1-c)*o
  let r := Z₂+B*F+b*G-(β+rho*b*γ)/2
  let s := B*G+(rho*A*γ+Z₃)/2
  let M₁ := (c-d)*a+(-1)*Z₁
  let M₂ := (c-d)*v+(-1)*Z₂
  let M₃ := (c-d)*o+(-1)*Z₃
  let W := pivot a v o l (t-(1+rho*B)/2) (w+rho*A*B/b/2) 0 0 0 0
  let D := pivot a v o l (t+rho*A/2) (w-rho*square A/b/2) F G (j+u/2) cd
  let V := pivot a v o l t w r s (k+u/2) cv
  let eta := h-l-(1-square c)*a-(1+c)*Z₁-2*(t-b*j)
  let gg := g*(1-g)
  let gw := h*(1-g)
  let ww := ell*h*(1-h)
  let C₁ := (square A*gg+2*A*B*gw+square B*ww)/square b
  let C₂ := (A*(gg-gw)+B*(gw-ww))/b
  let C₃ := gg-2*gw+ww
  let charge := (square c*a+(-c)*Z₁)*C₁ + 2*(square c*v+(-c)*Z₂)*C₂ + (square c*o+(-c)*Z₃)*C₃
  let psi := charge+((1-g)*cd+e*cv+β*u*e+γ*θ*e)
  let star := (1+x-2*x*y)*(1-y)*square (1-B*x*y)/((1+x)*(1-x*y)*square (1-y+b*y))
  ([a,a*o-square v,M₁,M₁*M₃-square M₂,W.1,D.1,D.2,V.1,V.2,β,γ,eta],11/10*star*eta-psi)

def middle (a b c d : α) :=
  let i := 27*b-8*a-d
  let j := 27*c-a-8*d
  let u := (2*i-j)/18
  let v := (2*j-i)/18
  [a,(a+u)/2,(a+2*u+v)/4,(a+3*(u+v)+d)/8,(d+2*v+u)/4,(d+v)/2,d]

def program (q : Data α) :=
  let a := step q 0
  let b := step q (1/3)
  let c := step q (2/3)
  let d := step q 1
  a.1 ++ d.1 ++ middle a.2 b.2 c.2 d.2

def check (pos : α → Bool) (q : Data α) := (program q).all pos

end Erdos1020.Slice.Traces.Pencil.Calc
end FilePencilProgram
