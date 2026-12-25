module

public import Vendor.Adapted.Far02SectionSpectral
public import Vendor.Erdos1020General.Group18BitProducts
public import Vendor.Erdos1020General.Group10ChordSandwich
public import Vendor.Erdos1020General.Group36PencilActual

@[expose] public section

/- Adapted from Rasmus Hjulskov, v2.0.0, MIT. See Vendor/README.md.
The scalar table and inequalities are checked in the kernel. -/

/- Erdos1020General/SectionCancel.lean -/
section SrcSectionCancel
/-! Cancellation of the self-correlation. We bound the unnormalized
covariance directly, keeping the squared test parameter explicit. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def benefit (x A y d u v w q p h : ℝ) :=
  2*w*p*(q+u*x*(A-h)) - d*x*p*(1-p) - w^2*y*v

theorem cancel_real {x A y d u v s w q p h m c z phi : ℝ} (hw : 0 ≤ w)
    (diag : 2*w*phi = 1-x)
    (cost : 2*w*(m+p*q-s*(p*h-c)+phi*z) ≤ d*x*p*(1-p)+(1-x)*z+w^2*y*v)
    (paid : u*(x*(A*p-c)) ≤ m) :
    benefit x A y d u v w q p h ≤ 2*w*(s-x*u)*(p*h-c) := by
  unfold benefit
  linarith only [cost,mul_le_mul_of_nonneg_left paid hw,congrArg (· * z) diag]

def phi (k : ℕ) := (1-1/(k:ℝ))/(2*(7/10:ℝ))
def floorC (n k r : ℕ) (g h p : ℝ) :=
  benefit (1/(k:ℝ)) (upWeight k r) (tau k r) (dropRate n r) (keep n k r)
    (variance (upWeight k r) (rate n r) g h p (4/5) (phi k)) (7/10)
    (meanCost (upWeight k r) (rate n r) g h) p h /
  (2*(7/10:ℝ)*(4/5-1/(k:ℝ)*keep n k r))

theorem cancel_pos (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    0 < 2*(7/10:ℝ)*(4/5-1/(k:ℝ)*keep n k r) := by
  have two : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hi : 1/(k:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) two
  have le : keep n k r ≤ 1 := sub_le_self _ (div_nonneg
    (mul_nonneg (rate_pos (by omega) (off_size hk (by omega) pop).2.1).le
      (up_nonneg hk (by omega))) (low_pos hk (by omega)).le)
  linarith only [hi,mul_le_of_le_one_right (by positivity : 0 ≤ 1/(k:ℝ)) le]

theorem cancel (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    floorC n k r (mean r (ind G)) (offMean r a H) (lastMean r a H) ≤ cross r a H := by
  have h := primed_cost hk hr pop ha p (4/5) (phi k) (7/10)
  dsimp only at h
  rw [primed_gap a (by omega) (off_size hk (by omega) pop).2.2, cross] at h
  rw [floorC,div_le_iff₀' (cancel_pos hk hr pop)]
  exact cancel_real (by norm_num : (0:ℝ) ≤ 7/10)
    (by unfold phi; ring : 2*(7/10:ℝ)*phi k = 1-1/(k:ℝ)) h
    (pay_corrected hk (by omega) pop ha ls p)

theorem weighted (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    w * floorC n k r (mean r (ind G)) (offMean r a H) (lastMean r a H) ≤ cross r a H := by
  have pos : 0 ≤ cross r a H := sub_nonneg.mpr (c01_le a (by omega)
    (off_size hk (by omega) pop).2.2 p)
  exact (mul_le_mul_of_nonneg_left (cancel hk hr pop ha ls p) hw).trans
    (mul_le_of_le_one_left pos hw')

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionCancel

/- Erdos1020General/SectionLast.lean -/
section SrcSectionLast
/-! The strengthened lower bound before applying the spectral comparison
on the full population. Only the relative last degree is left free. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def side (n k r : ℕ) (g h p w : ℝ) :=
  let A := upWeight k r
  let h0 := factor k r*h - 1/(k:ℝ)*R r*p
  A*h - theta k r*h^2 +
    (A*(1-1/(k:ℝ)/lowWeight k r)*p - beta k r*(p*h0 - w*floorC n k r g h0 p)) /
      factor k r

theorem factor_pos (k r : ℕ) : 0 < factor k r := by
  unfold factor R
  positivity

theorem last_lower (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    let W := nested (r-1) H
    let h := mean (r-1) H
    1/(k:ℝ) * (side n k r (mean r (ind G)) h (lastMean r a H) w +
      theta k r * (h^2 - ip r W (K r univ W))) ≤
    den n k r * ip r W (slack k r G H) := by
  have b := balance hk (by omega) pop ha ls p
  have l := weighted hk hr pop ha ls p hw hw'
  have e : factor k r * mean (r-1) H - 1/(k:ℝ)*R r*lastMean r a H = offMean r a H := by
    rw [split_avg a hk (by omega) pop,add_sub_cancel_right]
  have pos := factor_pos k r
  have add := mul_le_mul_of_nonneg_left l
    (mul_nonneg (by positivity : 0 ≤ 1/(k:ℝ)) (beta_nonneg hk (by omega : 2 ≤ r)))
  dsimp only [side]
  rw [e]
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_left_comm (factor k r) (1/(k:ℝ)),mul_add (factor k r),mul_add (factor k r),
    mul_div_cancel₀ _ pos.ne']
  unfold cross at add
  dsimp only at b
  linarith only [b,add]

theorem exists_final (h : 0 < n) : ∃ a : Fin n, Final a := by
  refine ⟨⟨n-1,by omega⟩,?_⟩
  intro i hi
  exact lt_of_le_of_ne (by rw [Fin.le_def]; simp only; omega) hi

theorem lower (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    let W := nested (r-1) H
    let h := mean (r-1) H
    ∃ z, 0 ≤ z ∧ z ≤ h ∧ ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      1/(k:ℝ) * (side n k r (mean r (ind G)) h z w +
        theta k r * (h^2 - ip r W (K r univ W))) ≤
      den n k r * ip r W (slack k r G H) := by
  have hn := (off_size hk (by omega) pop).2.1
  obtain ⟨a,ha⟩ := exists_final (by omega : 0 < n)
  have l := last_le hk (by omega) pop ha p
  exact ⟨lastMean r a H,l.1,l.2.1,fun _ hw hw' => last_lower hk hr pop ha ls p hw hw'⟩

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionLast

/- Erdos1020General/SectionRange.lean -/
section SrcSectionRange
/-! Sharpen the positive end of the higher spectral interval, and
retain the spectral square on the full upper layer. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces

theorem upper_endpoint (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    hi r (n-r) ≤ lo r (n-r) * xParam k := by
  apply mul_le_mul_of_nonneg_left _ (lo_nonneg _ _)
  have e := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).1
  have large := Nat.mul_le_mul_right r hk
  have m2 : k*(r-2) = k*r-k*2 := Nat.mul_sub _ _ _
  rw [e,Nat.sub_sub]
  exact lo_x (by omega : 2 ≤ k)
    (show k*((r-1)-1) ≤ (k*r-2)-1 by rw [Nat.sub_sub,show 1+1=2 from rfl,m2]; omega)

theorem enlarge {a b d R W Z : ℝ} (h : Band a b R W Z)
    (hb : b ≤ d) (hr : 0 ≤ R) : Band a d R W Z := by
  exact ⟨h.1,h.2.1.trans (mul_le_mul_of_nonneg_right hb hr),by
    linarith only [h.2.2,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h.1)]⟩

theorem projected_range (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (f : Row n → ℝ) :
    let l := linearGram r f f
    let c := lo r (n-r)
    Band c (c*xParam k) (cov r f f-l) (ip r (D r f) f-l) (ip r (D r f) (D r f)-l) := by
  have h := off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop
  exact enlarge (projected_fin hr h.2.2 f) (upper_endpoint hk hr pop)
    (sub_nonneg.mpr (linear_size (by omega) h.2.1 f).2)

theorem all_square (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (f : Row n → ℝ) :
    let c := lo r (n-r)
    ip r (D r f) (D r f) ≤ (1-c) * ip r (D r f) f + c * cov r f f := by
  have h := off_size hk (by omega : 2 ≤ r) pop
  have lt : hi r (n-r) ≤ 1 :=
    (hi_le_lo hr (by omega)).trans ((lo_bound hk hr pop).trans ((x_half hk).trans (by norm_num)))
  have sq := enlarge (projected_fin hr h.2.2 f) lt
    (sub_nonneg.mpr (linear_size (by omega) h.2.1 f).2)
  dsimp only
  linarith only [sq.2.2]

theorem D_gap (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :
    D r (upperTest k r G H) X =
      D r (nested (r-1) H) X + upWeight k r * D r (gapField r G H) X := by
  rw [split_test]
  simp only [D,mean,K,avg_add,avg_mul_left]
  ring

theorem gap_ip (hk : 2 ≤ k) (hr : 2 ≤ r) (G : Family n) (H f : Row n → ℝ) :
    ip r (D r (nested (r-1) H)) f =
      lowWeight (k+1) r * (ip r f (slack k r G H)-avgSlack k r G H*mean r f) -
      upWeight k r * ip r (D r (gapField r G H)) f := by
  have e : ip r (D r (upperTest k r G H)) f =
      lowWeight (k+1) r * (ip r f (slack k r G H)-avgSlack k r G H*mean r f) := by
    unfold ip dot mean
    rw [← avg_mul_left,← avg_sub,← avg_mul_left]
    refine avg_congr fun X _ => ?_
    rw [D_test hk hr]
    ring
  rw [← e]
  have h : D r (upperTest k r G H) = fun X =>
      D r (nested (r-1) H) X + upWeight k r * D r (gapField r G H) X := funext (D_gap _ _ _ _)
  rw [h,ip,ip,ip,EMC.Spec.add,scale,add_sub_cancel_right]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionRange

/- Erdos1020General/SectionDefect.lean -/
section SrcSectionDefect
/-! Keep the deletion loss as a single shared scalar in all three moments. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def defect (r : ℕ) (H : Row n → ℝ) :=
  mean (r-1) H - ip r (nested (r-1) H) (nested (r-1) H)

theorem deletion (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    1-liftFactor n r = 1/(r:ℝ)*factor k r := by
  have large := Nat.mul_le_mul_right r hk
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have a : n-(r-1) = k*r := by rw [pop,Nat.succ_mul]; omega
  rw [liftFactor,a,(off_size hk (by omega) pop).1,Nat.cast_sub (by omega : 1 ≤ k*r),
    Nat.cast_mul,factor,R,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  field_simp
  ring

def saving (k r : ℕ) (h : ℝ) := 1/(r:ℝ)*factor k r * upWeight (k+1) r * (1-h)

theorem defect_lower (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (p : OnLine (k+1) r G H) :
    (1-excess r G H)*saving k r (mean (r-1) H) ≤ defect r H := by
  have h := p.lift_square (off_size hk (by omega) pop).2.1.le
  rw [saving,← deletion hk hr pop,defect]
  rw [p.densities.2] at h ⊢
  linarith only [h]

theorem V_square (hr : 1 ≤ r) (hn : r ≤ n) (p : Pair k r G H) :
    cov r (gapField r G H) (gapField r G H) =
      excess r G H*(1-excess r G H)-defect r H := by
  have e : gapField r G H = blend r G H 1 (-1) := by
    funext X
    unfold gapField blend
    ring
  rw [cov,gap_mean hn,e,p.blend_square hr hn,defect,excess]
  ring

theorem T_square (hr : 1 ≤ r) (hn : r ≤ n) (p : OnLine (k+1) r G H) :
    let b := lowWeight (k+1) r
    let B := lowWeight k r
    let e := excess r G H
    cov r (upperTest k r G H) (upperTest k r G H) =
      (b*(1-b)+(B-b)^2*e)*(1-e) - B^2*defect r H := by
  dsimp only
  rw [cov,p.test_average hn,upperTest,p.blend_square hr hn,defect,p.densities.1,p.densities.2]
  unfold upWeight
  ring

theorem VT (hr : 1 ≤ r) (hn : r ≤ n) (p : OnLine (k+1) r G H) :
    cov r (upperTest k r G H) (gapField r G H) =
      lowWeight k r * defect r H -
        (lowWeight k r-lowWeight (k+1) r)*excess r G H*(1-excess r G H) := by
  have w : ip r (nested (r-1) H) (gapField r G H) = defect r H := by
    rw [defect,← lower_identity hn H]
    unfold ip dot mean
    rw [← avg_sub]
    refine avg_congr fun X hx => ?_
    have h := p.lift hr hx
    by_cases g : X ∈ G
    · rw [gapField,ind,ite_eq_left g]
      ring
    have e := le_antisymm (h.2.trans (show ind G X ≤ 0 by simp [ind,g])) h.1
    simp [gapField,e]
  have v := V_square hr hn p.toPair
  rw [cov,gap_mean hn] at v
  rw [cov,split_pair,w,p.test_average hn,gap_mean hn,upWeight]
  linarith only [congrArg (fun z => (1-lowWeight k r)*z) v]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionDefect

/- Erdos1020General/SectionGain.lean -/
section SrcSectionGain
/-! Eliminate the remaining disjoint self-product using the full spectral
square. Its price for the deletion gap uses the same variance saving. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces

theorem W_gap (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n) (G : Family n) (H : Row n → ℝ) :
    let W := nested (r-1) H
    let V := gapField r G H
    let h := mean (r-1) H
    let A := upWeight k r
    let U := slack k r G H
    h^2 - ip r W (K r univ W) = rate n r *
      (lowWeight (k+1) r * (ip r W U - A*ip r V U -
       avgSlack k r G H * (h-A*excess r G H)) + A^2 * ip r (D r V) V) := by
  let W := nested (r-1) H
  let V := gapField r G H
  have b := gap_ip hk hr G H W
  have e := gap_ip hk hr G H V
  have h := D_pair hr hn W W
  have l : mean r W = mean (r-1) H := lower_identity hn.le H
  have v : mean r V = excess r G H := gap_mean hn.le G H
  have sym : ip r (K r univ W) W = ip r W (K r univ W) := comm _ _ _
  rw [sym,l] at h
  change ip r (D r W) W = _ at b
  change ip r (D r W) V = _ at e
  rw [D_symmetric hr hn V W,l] at b
  rw [v] at e
  dsimp only
  rw [sq,← h,b,e]
  ring

theorem V_price (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (p : OnLine (k+1) r G H) :
    let c := lo r (n-r)
    let e := excess r G H
    let V := gapField r G H
    (ip r (D r V) (D r V)-c*(1-e)*(e-saving k r (mean (r-1) H))) / (1-c) ≤
      ip r (D r V) V := by
  have a := (off_size hk (by omega) pop).2.1
  have e := all_square hk hr pop (gapField r G H)
  dsimp only at e ⊢
  rw [V_square (by omega) a.le p.toPair] at e
  have pos : 0 < 1-lo r (n-r) := by linarith only [lo_bound hk hr pop,x_half hk]
  rw [div_le_iff₀ pos]
  linarith only [e,mul_le_mul_of_nonneg_left (defect_lower hk hr pop p) (lo_nonneg r (n-r))]

theorem theta_pos (hk : 2 ≤ k) (hr : 3 ≤ r) : 0 ≤ theta k r := by
  have u := up_nonneg hk (by omega : 2 ≤ r)
  have l := low_pos hk (by omega : 2 ≤ r)
  have h : R r ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast Nat.sub_le r 1) (Nat.cast_nonneg _)
  exact div_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right l.le h).trans (sub_nonneg.mp u)))
    (divisor hk _).le

theorem W_paid (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (p : OnLine (k+1) r G H) :
    let W := nested (r-1) H
    let V := gapField r G H
    let h := mean (r-1) H
    let e := excess r G H
    let A := upWeight k r
    let U := slack k r G H
    let c := lo r (n-r)
    rate n r * (lowWeight (k+1) r * (ip r W U - A*ip r V U -
       avgSlack k r G H * (h-A*e)) +
      A^2 * ((ip r (D r V) (D r V)-c*(1-e)*(e-saving k r h))/(1-c))) ≤
    h^2 - ip r W (K r univ W) := by
  have hn := (off_size hk (by omega) pop).2.1
  dsimp only
  rw [W_gap hk (by omega) hn G H]
  apply mul_le_mul_of_nonneg_left _ (rate_pos (by omega) hn).le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (V_price hk hr pop p) (sq_nonneg _))

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionGain

/- Erdos1020General/SectionMain.lean -/
section SrcSectionMain
/-! One mixed-moment inequality on the full slice. This is the lower
half of the scalar comparison, with the squared gap norm still present. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def xi (k r : ℕ) := 1/(k:ℝ)*theta k r

def Lower (n k r : ℕ) (g h p w e u M P j2 : ℝ) :=
  let c := lo r (n-r)
  let A := upWeight k r
  let b := lowWeight (k+1) r
  gap k r / b * side n k r g h p w - xi k r*u*(h-A*e) +
    xi k r * (A^2 / b) * ((j2-c*(1-e)*(e-saving k r h))/(1-c)) ≤
  (1-xi k r)*M + xi k r*A*P

theorem lower_scale {x d y b u A h e M P theta F J : ℝ}
    (hy : 0 < y) (hb : 0 < b) (ed : x/y = d)
    (test : x * (F + theta * (y*(b*(M-A*P-u*(h-A*e))+A^2*J))) ≤ y*b*M) :
    d/b*F - x*theta*u*(h-A*e) + x*theta*(A^2/b)*J ≤ (1-x*theta)*M+x*theta*A*P := by
  apply (mul_le_mul_iff_right₀ (mul_pos hy hb)).mp
  rw [← ed]
  field_simp
  linarith only [test]

theorem whole (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : OnLine (k+1) r G H) :
    let W := nested (r-1) H
    let V := gapField r G H
    let U := slack k r G H
    let h := mean (r-1) H
    ∃ z, 0 ≤ z ∧ z ≤ h ∧ ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      Lower n k r (mean r (ind G)) h z w (excess r G H) (avgSlack k r G H)
        (ip r W U) (ip r V U) (ip r (D r V) (D r V)) := by
  have hn := (off_size hk (by omega) pop).2.1
  obtain ⟨z,hz,le,l⟩ := lower hk hr pop ls p.toPair
  refine ⟨z,hz,le,fun w hw hw' => ?_⟩
  have sub := mul_le_mul_of_nonneg_left (W_paid hk hr pop p) (theta_pos hk hr)
  exact lower_scale (rate_pos (by omega) hn)
    (low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)) (inverse_rate hk (by omega) pop)
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl sub) (x_pos hk).le).trans (l w hw hw'))

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionMain

/- Erdos1020General/SectionEnergy.lean -/
section SrcSectionEnergy
/-! First and second moments of the linear projection. The product
field used to bound the remaining mixed term is centered. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

def linear (k r : ℕ) (G : Family n) (H : Row n → ℝ) := lin (label k r G H)
def tail (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  slack k r G H X - avgSlack k r G H - linear k r G H X
def prod (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (upperTest k r G H X-upWeight k r)/lowWeight (k+1) r * linear k r G H X - energy k r G H

variable (f : Frame k r M T)
include f

theorem L_mean (G : Family n) (H : Row n → ℝ) : mean r (linear k r G H) = 0 := by
  rw [linear,linear_mean f.within.le,lin,label_zero,mul_zero]

theorem L_sq (G : Family n) (H : Row n → ℝ) :
    ip r (linear k r G H) (linear k r G H) = energy k r G H := by
  have hr := f.hr
  rw [energy,variance_eq (by omega : 1 ≤ r) f.within (label_zero _ _ _ _)]
  simp only [ip,dot,linear,mean,sq]

theorem LT (G : Family n) (H : Row n → ℝ) :
    ip r (upperTest k r G H) (linear k r G H) = lowWeight (k+1) r * energy k r G H := by
  have hk := f.hm
  have hr := f.hr
  have e := scaled_energy hk (by omega) f.within G H
  rw [f.gram_test,cov,← linear,L_mean f,mul_zero,sub_zero,sq,mul_assoc] at e
  exact mul_left_cancel₀ (low_pos (by omega) (by omega)).ne' e

theorem LU (G : Family n) (H : Row n → ℝ) :
    ip r (slack k r G H) (linear k r G H) = energy k r G H := by
  have hk := f.hm
  have hr := f.hr
  have h := disjoint_lin (by omega : 1 ≤ r) f.room_all (upperTest k r G H) (label k r G H)
  have e : D r (upperTest k r G H) = fun X =>
      lowWeight (k+1) r * (slack k r G H X - avgSlack k r G H) :=
    funext (D_test hk (by omega) _ _)
  rw [e,cov,← linear,L_mean f,mul_zero,sub_zero,LT f] at h
  apply mul_left_cancel₀ (low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)).ne'
  rw [← h]
  have z : avg (space r (Fin n)) (linear k r G H) = 0 := L_mean f G H
  unfold ip dot
  simp only [mul_assoc,sub_mul,avg_mul_left,avg_sub,z,mul_zero,sub_zero]

theorem prod_mean (G : Family n) (H : Row n → ℝ) : mean r (prod k r G H) = 0 := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have ne : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using f.within.le)
  have e := LT f G H
  have z := L_mean f G H
  unfold ip dot at e
  unfold mean at z ⊢
  unfold prod
  rw [avg_sub,avg_const ne]
  simp_rw [div_mul_eq_mul_div,div_eq_mul_inv]
  rw [avg_mul_right]
  simp_rw [sub_mul]
  rw [avg_sub,avg_mul_left,e,z]
  field_simp
  ring

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionEnergy

/- Erdos1020General/SectionBoundary.lean -/
section SrcSectionBoundary
/-! Retain the product with the disjoint gap field in the boundary
inequality. No upper estimate on this product is used here. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n} (f : Frame k r M T)
include f

theorem mixed_prod (G : Family n) (H : Row n → ℝ) :
    ip r (D r (nested (r-1) H)) (prod k r G H) = (-Slice.mixed k r G H H (label k r G H)) := by
  have e := f.mean_J H
  rw [← second_eq f.within.le,Slice.mixed]
  unfold ip dot prod linear
  simp_rw [mul_sub]
  rw [avg_sub,avg_mul_right,show avg (space r (Fin n)) (secondField r H) = 0 from e,
    zero_mul,sub_zero,div_eq_mul_inv,← avg_mul_right,← neg_one_mul,← avg_mul_left]
  refine avg_congr fun X _ => ?_
  ring

theorem prod_slack (G : Family n) (H : Row n → ℝ) :
    let U := slack k r G H
    let L := linear k r G H
    let v := energy k r G H
    lowWeight (k+1) r * ip r (prod k r G H) U =
      mean r (fun X => upperTest k r G H X * L X * U X) -
        (upWeight k r + lowWeight (k+1) r * avgSlack k r G H)*v := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have e : ip r (prod k r G H) (slack k r G H) =
      (mean r (fun X => upperTest k r G H X * linear k r G H X * slack k r G H X) -
        upWeight k r * ip r (slack k r G H) (linear k r G H)) / lowWeight (k+1) r -
      energy k r G H * mean r (slack k r G H) := by
    unfold ip dot mean
    rw [div_eq_mul_inv,← avg_mul_left,← avg_sub,← avg_mul_right,← avg_mul_left,← avg_sub]
    refine avg_congr fun X _ => ?_
    unfold prod
    ring
  dsimp only
  rw [e,LU f,f.mean_U,mul_sub,mul_div_cancel₀ _ b.ne']
  ring

theorem mixed_gain (G : Family n) (H : Row n → ℝ) :
    let U := slack k r G H
    let L := linear k r G H
    let v := energy k r G H
    (-Slice.mixed k r G H H (label k r G H)) =
      mean r (fun X => upperTest k r G H X * L X * U X) -
        (upWeight k r + lowWeight (k+1) r * avgSlack k r G H)*v -
      upWeight k r * ip r (D r (gapField r G H)) (prod k r G H) := by
  have hr := f.hr
  rw [← mixed_prod f,gap_ip f.hm (by omega),prod_mean f,mul_zero,sub_zero,prod_slack f]

theorem boundary_pay (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    let W := nested (r-1) H
    let U := slack k r G H
    let L := linear k r G H
    let v := energy k r G H
    let A := upWeight k r
    let B := lowWeight (k+1) r
    let h := mean (r-1) H
    let d := rate n r
    mean r (fun X => (1-W X+d*(1-upperTest k r G H X))*L X*U X) +
      d*A*ip r (D r (gapField r G H)) (prod k r G H) ≤
    (1+d-h-d*(A+B*avgSlack k r G H))*v := by
  have h := Pencil.small_boundary f p ls
  rw [Pencil.no_deletion,← linear] at h
  have e := congrArg (rate n r * ·) (mixed_gain f G H)
  have l := LU f G H
  dsimp only at e ⊢
  have a : ∀ (u w t z : Row n → ℝ) (d : ℝ),
      mean r (fun X => (1-w X+d*(1-t X))*z X*u X) =
        (1+d) * ip r u z - mean r (fun X => w X*z X*u X) -
        d * mean r (fun X => t X*z X*u X) := by
    intro u w t z d
    unfold mean ip dot
    rw [← avg_mul_left,← avg_sub,← avg_mul_left,← avg_sub]
    exact avg_congr fun X _ => by ring
  rw [a,l]
  linarith only [e,h]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionBoundary

/- Erdos1020General/SectionMissing.lean -/
section SrcSectionMissing
/-! Complete a square on the missing upper rows and a different square
on the other rows. No sign assumption on the gap of the two fields is needed. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def lost (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (1-ind G X)*(linear k r G H X + slack k r G H X)

def priceLoss (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (1-nested (r-1) H X + rate n r*(1-upperTest k r G H X)) *
    linear k r G H X * slack k r G H X

def distance (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (linear k r G H X - slack k r G H X)^2

theorem on_row {d a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1+d) (l u : ℝ) :
    -(1+d)/4*(l-u)^2 ≤ a*l*u := by
  linarith only [mul_nonneg ha (sq_nonneg (l+u)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (l-u))]

theorem off_row {d : ℝ} (hd : 0 ≤ d) (q l u : ℝ) :
    -(1+d)*q*(l+u)-(1+d)*q^2-(1+d)/4*(l-u)^2 ≤ (1+d)*l*u := by
  linarith only [mul_nonneg (add_nonneg zero_le_one hd) (sq_nonneg (l+u+2*q))]

theorem missing_point (hk : 2 ≤ k) (hr : 2 ≤ r) (p : Pair (k+1) r G H)
    (q : ℝ) (X : Row n) (hx : X ∈ space r (Fin n)) :
    let d := rate n r
    (-(1+d))*q*lost k r G H X-(1+d)*q^2*(1-ind G X)-(1+d)/4*distance k r G H X ≤
      priceLoss k r G H X := by
  have hd : 0 ≤ rate n r := by unfold rate; positivity
  have h := p.lift (by omega) hx
  dsimp only [priceLoss,lost,distance]
  by_cases inG : X ∈ G
  · have gg : ind G X = 1 := by simp [ind,inG]
    rw [gg,sub_self,zero_mul,mul_zero,mul_zero,sub_zero,zero_sub,← neg_mul,← neg_div]
    have w := h.2.trans gg.le
    have t := p.blend_prob hr k hk X hx
    exact on_row (add_nonneg (sub_nonneg.mpr w) (mul_nonneg hd (sub_nonneg.mpr t.2)))
      (by linarith only [h.1,mul_nonneg hd t.1]) _ _
  have g : ind G X = 0 := by simp [ind,inG]
  have w := le_antisymm (h.2.trans g.le) h.1
  have u : upperTest k r G H X = 0 := by simp [upperTest,blend,g,w]
  rw [g,w,u,sub_zero,one_mul,mul_one,mul_one]
  exact off_row hd _ _ _

theorem missing_avg (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r ≤ n) (p : Pair (k+1) r G H)
    (q : ℝ) :
    let d := rate n r
    (-(1+d))*q*mean r (lost k r G H) - (1+d)*q^2*(1-mean r (ind G)) -
      (1+d)/4*mean r (distance k r G H) ≤ mean r (priceLoss k r G H) := by
  have ne : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa)
  have s := avg_mono (missing_point hk hr p q)
  simp only [avg_sub,avg_mul_left,avg_const ne] at s
  exact s

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionMissing

/- Erdos1020General/SectionLost.lean -/
section SrcSectionLost
/-! Compute the terms left by the two squares. The linear variance
contribution in the first identity will cancel the one in the boundary test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n} (f : Frame k r M T)
include f

theorem lost_eq (G : Family n) (H : Row n → ℝ) :
    let V := gapField r G H
    let W := nested (r-1) H
    let U := slack k r G H
    let B := lowWeight k r
    (-mean r (lost k r G H)) =
      lowWeight (k+1) r * energy k r G H + ip r W U + (1+B)*ip r V U -
      (1+B*excess r G H) * avgSlack k r G H - B * ip r V (tail k r G H) := by
  let V := gapField r G H
  let W := nested (r-1) H
  let U := slack k r G H
  let L := linear k r G H
  let B := lowWeight k r
  let u := avgSlack k r G H
  have e : mean r (lost k r G H) =
      mean r L + mean r U - ip r (upperTest k r G H) L -
        ip r W U - (1+B)*ip r V U + (B*mean r V)*u + B*ip r V (tail k r G H) := by
    unfold ip dot mean
    rw [← avg_add,← avg_sub,← avg_sub,← avg_mul_left,← avg_sub,← avg_mul_left,
      ← avg_mul_right,← avg_add,← avg_mul_left,← avg_add]
    refine avg_congr fun X _ => ?_
    dsimp only [V,W,U,L,u,B,lost,tail,upperTest,blend,upWeight,gapField]
    ring
  dsimp only [V,W,U,L,u,B] at e
  dsimp only
  rw [e,L_mean f,f.mean_U,LT f,gap_mean f.within.le]
  ring

theorem distance_eq (G : Family n) (H : Row n → ℝ) :
    mean r (distance k r G H) =
      ip r (slack k r G H) (slack k r G H) - energy k r G H := by
  have e : mean r (distance k r G H) =
      ip r (linear k r G H) (linear k r G H) -
      2*ip r (slack k r G H) (linear k r G H) + ip r (slack k r G H) (slack k r G H) := by
    unfold ip dot mean
    rw [← avg_mul_left,← avg_sub,← avg_add]
    exact avg_congr fun X _ => by unfold distance; ring
  rw [e,L_sq f,LU f]
  ring

def higherLoss (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  cov r (upperTest k r G H) (upperTest k r G H) / (lowWeight (k+1) r)^2 -
    energy k r G H

theorem cost_scale (G : Family n) (H : Row n → ℝ) :
    let T := upperTest k r G H
    (lowWeight (k+1) r)^2 * higherLoss k r G H = cov r T T - linearGram r T T := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  dsimp only
  rw [higherLoss,mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ b.ne'),scaled_energy hk (by omega) f.within]

theorem cost_pos (G : Family n) (H : Row n → ℝ) : 0 ≤ higherLoss k r G H := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  exact nonneg_of_mul_nonneg_right ((cost_scale f G H).symm ▸
    sub_nonneg.mpr (linear_size (by omega) f.within _).2) (pow_pos b 2)

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionLost
