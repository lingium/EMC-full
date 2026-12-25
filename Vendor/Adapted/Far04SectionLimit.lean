module

public import Vendor.Adapted.Far03SectionCancel
public import Vendor.Erdos1020General.Group11LabelFourth
public import Vendor.Erdos1020General.Group36PencilActual
public import Vendor.Erdos1020General.PencilFront

@[expose] public section

/- Adapted from Rasmus Hjulskov, v2.0.0, MIT. See Vendor/README.md.
The scalar table and inequalities are checked in the kernel. -/

/- Erdos1020General/SectionLimit.lean -/
section SrcSectionLimit
/-! Use the upper-slice multipliers above degree one both in the total
payoff and in the mean square difference of the two fields. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n} (f : Frame k r M T)
include f

theorem distance_limit (G : Family n) (H : Row n → ℝ) :
    mean r (distance k r G H) ≤
      xParam k^2*higherLoss k r G H + avgSlack k r G H ^ 2 := by
  have hr := f.hr
  have hk := f.hm
  have hn := f.room_all
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have lh := lo_bound hk hr f.ground
  have h := (projected_fin hr f.room_all (upperTest k r G H)).square_bound
    (hi_le_lo hr (by omega))
  apply (mul_le_mul_iff_right₀ (pow_pos b 2)).mp
  rw [distance_eq f,mul_add,mul_left_comm _ (xParam k ^ 2),cost_scale f]
  have e := f.field_centered G H
  have g := scaled_energy hk (by omega) f.within G H
  have a := (linear_size (by omega) f.within (upperTest k r G H)).2
  have d : lo r (n-r)^2 ≤ xParam k^2 :=
    pow_le_pow_left₀ (lo_nonneg _ _) lh 2
  have r1 := h.trans (mul_le_mul_of_nonneg_right d (sub_nonneg.mpr a))
  dsimp only at e
  rw [e,g] at r1
  rw [g]
  linarith only [r1]

theorem total_limit (hk : 3 ≤ k) (G : Family n) (H : Row n → ℝ) :
    let U := slack k r G H
    let V := gapField r G H
    let W := nested (r-1) H
    ip r W U + upWeight k r * ip r V U ≤
      lowWeight (k+1) r * (energy k r G H + xParam k ^ 2*higherLoss k r G H) +
      mean r (upperTest k r G H) * avgSlack k r G H := by
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have e := total_decomposition f.hm (by omega) f.within G H
  dsimp only [totalSlack] at e
  rw [split_pair] at e
  have h := (projected_fin hr f.room_all (upperTest k r G H)).2.1
  have a := (linear_size (by omega) f.within (upperTest k r G H)).2
  have t := h.trans (mul_le_mul_of_nonneg_right (hi_bound hk hr f.ground) (sub_nonneg.mpr a))
  rw [← cost_scale f,scaled_energy f.hm (by omega) f.within] at t
  dsimp only
  apply (mul_le_mul_iff_right₀ b).mp
  linarith only [e,t]

theorem pay_nonneg (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    0 ≤ ip r (gapField r G H) (slack k r G H) := by
  have hr := f.hr
  refine div_nonneg (sum_nonneg fun X hx => ?_) (Nat.cast_nonneg _)
  have h := p.lift (by omega) hx
  by_cases g : X ∈ G
  · exact mul_nonneg (sub_nonneg.mpr h.2) (p.localizes f.hm (by omega) f.ground ls X g).1
  have z : ind G X = 0 := by simp [ind,g]
  simp [gapField,z,le_antisymm (h.2.trans z.le) h.1]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionLimit

/- Erdos1020General/SectionSquare.lean -/
section SrcSectionSquare
/-! Choose the square's center so the first variance cancels exactly.
The two mixed terms are still signed and can be priced separately. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

def offset (n k r : ℕ) (e : ℝ) :=
  (lowWeight k r + upWeight k r*e/(1+rate n r))/lowWeight (k+1) r

def Upper (n k r : ℕ) (e u m p D vj jz : ℝ) :=
  let q := offset n k r e
  let d := rate n r
  let A := upWeight k r
  let B := lowWeight k r
  let b := lowWeight (k+1) r
  (1+d)*q*(m+(1+B)*p-b*q*(1-e)-(1+B*e)*u-B*vj) + d*A*jz ≤
    (1+d)/4*(xParam k^2*D+u^2)

theorem offset_pos (hk : 2 ≤ k) (hr : 2 ≤ r) (n : ℕ) {e : ℝ} (he : 0 ≤ e) :
    0 < offset n k r e := by
  have hd : 0 ≤ rate n r := by unfold rate; positivity
  exact div_pos (add_pos_of_pos_of_nonneg (low_pos hk hr)
    (div_nonneg (mul_nonneg (up_nonneg hk hr) he) (by positivity))) (low_pos (by omega) hr)

theorem adjusted {b B d e g h u : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hg : g = 1-b+b*e) (hh : h = (1-b)*(1-e)) (hu : d*b*u = -(B-b)*(1-e)) :
    1+d-h-d*((1-B)+b*u) = (1+d)*b*((B+(1-B)*e/(1+d))/b) ∧ 1-g = b*(1-e) := by
  constructor
  · rw [mul_assoc,mul_div_cancel₀ _ hb.ne',mul_add (1+d),mul_div_cancel₀ _ (by positivity : (1+d) ≠ 0)]
    linarith only [hh,hu]
  linarith only [hg]

variable (f : Frame k r M T)
include f

theorem square_center (p : OnLine (k+1) r G H) :
    let b := lowWeight (k+1) r
    let d := rate n r
    let e := excess r G H
    let u := avgSlack k r G H
    1+d-mean (r-1) H-d*(upWeight k r+b*u) = (1+d)*b*offset n k r e ∧
      1-mean r (ind G) = b*(1-e) := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have d := rate_pos (by omega) f.within
  exact adjusted b d p.densities.1 p.densities.2
    (by rw [p.slack_mean f.within.le,mul_div_cancel₀ _ (mul_pos d b).ne'])

theorem square (ls : LSStatement k r) (p : OnLine (k+1) r G H) :
    let V := gapField r G H
    let U := slack k r G H
    Upper n k r (excess r G H) (avgSlack k r G H)
      (ip r (nested (r-1) H) U) (ip r V U) (higherLoss k r G H)
      (ip r V (tail k r G H)) (ip r (D r V) (prod k r G H)) := by
  have hr := f.hr
  let q := offset n k r (excess r G H)
  have a := missing_avg f.hm (by omega) f.within.le p.toPair q
  have h := boundary_pay f ls p.toPair
  obtain ⟨ce,ge⟩ := square_center f p
  dsimp only at a h
  rw [ge] at a
  rw [ce] at h
  have z := lost_eq f G H
  dsimp only at z
  have hd : 0 ≤ rate n r := by unfold rate; positivity
  have t := mul_le_mul_of_nonneg_left (distance_limit f G H)
    (by positivity : 0 ≤ (1+rate n r)/4)
  have eq := congrArg (fun w => (1+rate n r)*q*w) z
  unfold priceLoss at a
  dsimp only [q,Upper] at a h eq ⊢
  linarith only [a,h,t,eq]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionSquare

/- Erdos1020General/SectionMidpoint.lean -/
section SrcSectionMidpoint
/-! Recenter the higher disjoint multipliers at the midpoint of their
spectral interval. This keeps the mixed term in the upper bound. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

def c₁ (n k r : ℕ) := lo r (n-r)*(1-xParam k)/2
def c₂ (n k r : ℕ) := lo r (n-r)*(1+xParam k)/2

def middle (k r : ℕ) (g : Row n → ℝ) (X : Row n) :=
  Drest r g X + c₁ n k r * rest r g X

theorem scalar_band {a x U V W : ℝ} (h : Band a (a*x) U V W) :
    W+2*(a*(1-x)/2)*V+(a*(1-x)/2)^2*U ≤ (a*(1+x)/2)^2*U := by
  linarith only [h.2.2]

theorem combination (r : ℕ) (f g : Row n → ℝ) (a : ℝ) :
    ip r (fun X => f X+a*g X) (fun X => f X+a*g X) =
    ip r f f + 2*a*ip r f g + a^2*ip r g g := by
  unfold ip dot
  rw [← avg_mul_left,← avg_add,← avg_mul_left,← avg_add]
  exact avg_congr fun X _ => by ring

theorem middle_norm (f : Frame k r M T) (hk : 3 ≤ k) (G : Family n) (H : Row n → ℝ) :
    let Q := middle k r (upperTest k r G H)
    ip r Q Q ≤ c₂ n k r ^ 2 * (lowWeight (k+1) r ^ 2 * higherLoss k r G H) := by
  have hr := f.hr
  have h : 2*r ≤ Fintype.card (Fin n) := by simpa using f.room_all
  have e := scalar_band (projected_range hk hr f.ground (upperTest k r G H))
  dsimp only
  unfold middle
  rw [combination,second_pair (by omega) h,first_pair (by omega) h,
    rest_pair (by omega) (by omega),cost_scale f]
  exact e

theorem middle_zero (f : Frame k r M T) (g : Row n → ℝ) :
    mean r (middle k r g) = 0 := by
  have hr := f.hr
  have h : 2*r ≤ Fintype.card (Fin n) := by simpa using f.room_all
  have a : mean r (Drest r g) = 0 := (van_Drest (by omega) h g).mean (by decide)
  have b : mean r (rest r g) = 0 := (van_rest (by omega) (by omega) g).mean (by decide)
  unfold mean middle
  unfold mean at a b
  rw [avg_add,avg_mul_left,a,b,mul_zero,zero_add]

theorem middle_young (f : Frame k r M T) (hk : 3 ≤ k) (G : Family n) (H : Row n → ℝ)
    (t : ℝ) :
    let V := gapField r G H
    let Q := middle k r (upperTest k r G H)
    2*t * ip r V Q ≤ t^2 * cov r V V + c₂ n k r ^ 2 *
      (lowWeight (k+1) r ^ 2 * higherLoss k r G H) := by
  let V := gapField r G H
  let Q := middle k r (upperTest k r G H)
  let C := shift V (mean r V)
  have m : ip r C Q = ip r V Q := by
    have e : avg (space r (Fin n)) Q = 0 := middle_zero f _
    unfold ip dot C shift
    simp only [sub_mul,avg_sub,avg_mul_left,e,mul_zero,sub_zero]
  have z : ip r C C = cov r V V := by
    rw [← centered_square f.within.le]
    simp only [ip,dot,C,shift,sq]
  have s : 2*t*ip r C Q ≤ t^2*ip r C C + ip r Q Q := by
    unfold ip dot
    rw [← avg_mul_left,← avg_mul_left,← avg_add]
    refine avg_mono fun X _ => ?_
    linarith only [sq_nonneg (C X*t-Q X)]
  rw [m,z] at s
  exact s.trans (add_le_add le_rfl (middle_norm f hk G H))

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionMidpoint

/- Erdos1020General/SectionMidterm.lean -/
section SrcSectionMidterm
/-! Evaluate the centered mixed term using the true deletion loss. In
the final estimate the preceding identity allows the loss to be bounded from below. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

theorem ip_tail (hn : r ≤ n) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    let V := gapField r G H
    ip r V (linear k r G H) =
      ip r V (slack k r G H) - excess r G H * avgSlack k r G H - ip r V (tail k r G H) := by
  dsimp only
  rw [← gap_mean hn]
  unfold ip dot mean
  rw [← avg_mul_right,← avg_sub,← avg_sub]
  exact avg_congr fun X _ => by unfold tail; ring

theorem V_middle (f : Frame k r M T) (p : OnLine (k+1) r G H) :
    let Q := middle k r (upperTest k r G H)
    let V := gapField r G H
    let B := lowWeight k r
    let b := lowWeight (k+1) r
    let e := excess r G H
    let c := c₁ n k r
    ip r V Q = b*(1+c)*ip r V (tail k r G H) +
      c*(B*defect r H - (B-b)*e*(1-e) -
        b*(ip r V (slack k r G H)-e*avgSlack k r G H)) := by
  let V := gapField r G H
  let Z := upperTest k r G H
  let b := lowWeight (k+1) r
  let c := c₁ n k r
  have hr := f.hr
  have e : ip r V (middle k r Z) =
      b*ip r V (tail k r G H) + c*(cov r Z V - b*ip r V (linear k r G H)) := by
    unfold cov ip dot mean
    rw [← avg_mul_left,← avg_mul_left,← avg_sub,← avg_mul_left,← avg_sub,
      ← avg_mul_left,← avg_add]
    refine avg_congr fun X _ => ?_
    unfold middle Drest rest Z
    rw [D_test f.hm (by omega),label_lin f.hm (by omega)]
    unfold b c tail linear mean
    ring
  dsimp only [V,Z,b,c] at e
  dsimp only
  rw [e,ip_tail f.within.le,VT (by omega) f.within.le p]
  ring

def Mid (n k r : ℕ) (h e u P D vj : ℝ) :=
  let c := c₁ n k r
  let d := c₂ n k r
  let B := lowWeight k r
  let b := lowWeight (k+1) r
  ∀ t : ℝ, 0 ≤ t →
    2*t*(b*(1+c)*vj +
      c*(B*(1-e)*saving k r h - (B-b)*e*(1-e)-b*(P-e*u))) ≤
    t^2*((1-e)*(e-saving k r h)) + d^2*(b^2*D)

theorem mid (f : Frame k r M T) (hk : 3 ≤ k) (p : OnLine (k+1) r G H) :
    let V := gapField r G H
    Mid n k r (mean (r-1) H) (excess r G H) (avgSlack k r G H)
      (ip r V (slack k r G H)) (higherLoss k r G H) (ip r V (tail k r G H)) := by
  intro V t ht
  have hr := f.hr
  have cp : 0 ≤ c₁ n k r := div_nonneg
    (mul_nonneg (lo_nonneg _ _) (sub_nonneg.mpr ((x_half f.hm).trans (by norm_num))))
    (by norm_num)
  have s := middle_young f hk G H t
  dsimp only at s
  rw [V_middle f p,V_square (by omega) f.within.le p.toPair] at s
  have h := defect_lower f.hm hr f.ground p
  have a := mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) cp)
      (low_pos f.hm (by omega : 2 ≤ r)).le)
  have l := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  dsimp only [V]
  linarith only [s,a,l]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionMidterm

/- Erdos1020General/SectionProduct.lean -/
section SrcSectionProduct
/-! Bound the centered product norm by two weighted squares. The free
parameter will allow a rational bound independent of the variance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

theorem weighted_sq {w A : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (ha : 0 ≤ 2*A-1)
    (l t : ℝ) :
    let C := 2*A-1
    let T := A+(1-A)*w
    ((T-A)*l)^2 ≤ A^2*l^2 - 2*C*t*(T*l) + C*t^2*(w+C*(1-w)) := by
  dsimp only
  linarith only [mul_nonneg (mul_nonneg ha hw) (sq_nonneg (l-t)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (A*l-(2*A-1)*t)),
    mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hu)) (sq_nonneg ((1-A)*l))]

theorem weighted_point (r0 : 1 ≤ r) (ha : 0 ≤ 2*upWeight k r-1) (p : Pair (k+1) r G H)
    (t : ℝ) (X : Row n) (hx : X ∈ space r (Fin n)) :
    let A := upWeight k r
    let C := 2*A-1
    let L := linear k r G H X
    let T := upperTest k r G H X
    ((T-A)*L)^2 ≤ A^2*L^2 - 2*C*t*(T*L) +
      C*t^2*(nested (r-1) H X + C*gapField r G H X) := by
  have h := p.lift r0 hx
  by_cases g : X ∈ G
  · have gg : ind G X = 1 := by simp [ind,g]
    have w := weighted_sq h.1 (h.2.trans gg.le) ha (linear k r G H X) t
    dsimp only [upperTest,blend,gapField] at w ⊢
    rw [gg,mul_one]
    rw [upWeight,sub_sub_cancel] at w
    exact w
  have z : ind G X = 0 := by simp [ind,g]
  have e := le_antisymm (h.2.trans z.le) h.1
  simp only [upperTest,blend,gapField,z,e]
  exact le_of_eq (by ring)

variable (f : Frame k r M T)
include f

theorem product_id (G : Family n) (H : Row n → ℝ) :
    let A := upWeight k r
    let b := lowWeight (k+1) r
    let v := energy k r G H
    let Y := prod k r G H
    mean r (fun X => ((upperTest k r G H X-A)*linear k r G H X)^2) =
      b^2 * (ip r Y Y + v^2) := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have ne : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using f.within.le)
  have e := prod_mean f G H
  generalize he : energy k r G H = v
  have e' : 2*v*mean r (prod k r G H) = 0 := by rw [e,mul_zero]
  dsimp only
  rw [← add_zero (ip r _ _ + _),← e']
  unfold mean ip dot
  rw [← avg_const ne (v^2),← avg_add,← avg_mul_left,← avg_add,← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [prod,he]
  field_simp
  ring

theorem product_norm (p : Pair (k+1) r G H) (ha : 0 ≤ 2*upWeight k r-1) (t : ℝ) :
    let A := upWeight k r
    let C := 2*A-1
    let b := lowWeight (k+1) r
    let v := energy k r G H
    let Y := prod k r G H
    b^2*(ip r Y Y + v^2) ≤ A^2*v - 2*C*t*(b*v) +
      C*t^2*(mean (r-1) H + C*excess r G H) := by
  have hr := f.hr
  have h := avg_mono (weighted_point (by omega) ha p t)
  dsimp only at h ⊢
  simp only [avg_add,avg_sub,avg_mul_left] at h
  rw [← product_id f,← lower_identity f.within.le H,← gap_mean f.within.le,
    ← LT f,← L_sq f]
  unfold ip dot mean
  simpa only [sq] using h

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionProduct

/- Erdos1020General/SectionNorm.lean -/
section SrcSectionNorm
/-! Optimize the two weighted squares. Clearing the scalar denominators
leaves a polynomial inequality for the final mixed term. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

theorem optimize {b A C K z v : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hK : 0 < K)
    (test : ∀ t : ℝ, b^2*(z+v^2) ≤ A^2*v - 2*C*t*(b*v) + C*t^2*K) :
    4*b^4*(C+K)*z ≤ A^4*K := by
  have h := test (b*v/K)
  have e : b^2*K*z ≤ A^2*K*v - b^2*(C+K)*v^2 := by
    have q : K * (A^2*v-2*C*(b*v/K)*(b*v)+C*(b*v/K)^2*K) =
        A^2*K*v-C*b^2*v^2 := by
      field_simp
      ring
    have u := mul_le_mul_of_nonneg_left h hK.le
    rw [q] at u
    linarith only [u]
  have l := mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ 4*b^2*(C+K))
  apply (mul_le_mul_iff_right₀ hK).mp
  linarith only [l,sq_nonneg (2*b^2*(C+K)*v-A^2*K)]

def Norm (k r : ℕ) (h e j2 jz : ℝ) :=
  let A := upWeight k r
  let C := 2*A-1
  let b := lowWeight (k+1) r
  let K := h+C*e
  0 ≤ C → 0 < K → 4*b^4*(C+K)*jz^2 ≤ A^4*K*j2

theorem norm (f : Frame k r M T) (p : OnLine (k+1) r G H) :
    let V := gapField r G H
    let J := D r V
    Norm k r (mean (r-1) H) (excess r G H) (ip r J J) (ip r J (prod k r G H)) := by
  intro V J hC hK
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have q := optimize b hC hK (product_norm f p.toPair hC)
  have l := Exterior.ip_cauchy r J (prod k r G H)
  have jp : 0 ≤ ip r J J := nonneg _ _
  apply le_trans (mul_le_mul_of_nonneg_left l
    (mul_nonneg (by positivity) (add_nonneg hC hK.le)))
  rw [← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right q jp

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionNorm

/- Erdos1020General/SectionPacket.lean -/
section SrcSectionPacket
/-! Reduction of the far-region comparison to real scalars. The values
of the lower density, test mean and slack mean are fixed by the score line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

def densityG (k r : ℕ) (e : ℝ) := upWeight (k+1) r + lowWeight (k+1) r * e
def densityH (k r : ℕ) (e : ℝ) := upWeight (k+1) r * (1-e)
def meanT (k r : ℕ) (e : ℝ) := upWeight k r +
  (lowWeight k r-lowWeight (k+1) r)*(1-e)
def meanU (n k r : ℕ) (e : ℝ) := -(lowWeight k r-lowWeight (k+1) r)*(1-e) /
  (rate n r*lowWeight (k+1) r)

structure Numbers where
  e : ℝ
  last : ℝ
  v : ℝ
  D : ℝ
  m : ℝ
  p : ℝ
  vj : ℝ
  j2 : ℝ
  jz : ℝ

def ceiling (k r : ℕ) (e : ℝ) :=
  let b := lowWeight (k+1) r
  let B := lowWeight k r
  (b*(1-b)+(B-b)^2*e-B^2*saving k r (densityH k r e))*(1-e)

structure Necessary (n k r : ℕ) (s : Numbers) : Prop where
  normal : eMin (k+1) r + 3/10 ≤ s.e
  open_end : s.e < 1
  last0 : 0 ≤ s.last
  last1 : s.last ≤ densityH k r s.e
  p0 : 0 ≤ s.p
  d0 : 0 ≤ s.D
  j0 : 0 ≤ s.j2
  variance : lowWeight (k+1) r ^ 2 * (s.v+s.D) ≤ ceiling k r s.e
  total : s.m + upWeight k r * s.p ≤
    lowWeight (k+1) r * (s.v+xParam k^2*s.D) + meanT k r s.e * meanU n k r s.e
  low : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
    Lower n k r (densityG k r s.e) (densityH k r s.e) s.last w s.e
      (meanU n k r s.e) s.m s.p s.j2
  high : Upper n k r s.e (meanU n k r s.e) s.m s.p s.D s.vj s.jz
  mixed : Mid n k r (densityH k r s.e) s.e (meanU n k r s.e) s.p s.D s.vj
  norm : Norm k r (densityH k r s.e) s.e s.j2 s.jz

theorem variance_bound (f : Frame k r M T) (p : OnLine (k+1) r G H) :
    lowWeight (k+1) r ^ 2 * (energy k r G H + higherLoss k r G H) ≤
      ceiling k r (excess r G H) := by
  have hr := f.hr
  have h := mul_le_mul_of_nonneg_left (defect_lower f.hm hr f.ground p) (sq_nonneg (lowWeight k r))
  rw [p.densities.2] at h
  rw [mul_add,cost_scale f,scaled_energy f.hm (by omega) f.within,
    T_square (by omega) f.within.le p]
  dsimp only [ceiling,densityH]
  linarith only [h]

theorem reduce (f : Frame k r M T) (hk : 3 ≤ k) (ls : LSStatement k r)
    (p : OnLine (k+1) r G H) (lo : eMin (k+1) r + 3/10 ≤ excess r G H)
    (hi : excess r G H < 1) :
    ∃ s, Necessary n k r s := by
  let V := gapField r G H
  let U := slack k r G H
  let W := nested (r-1) H
  let J := D r V
  have l := whole f.hm f.hr f.ground ls p
  have u := square f ls p
  have m := mid f hk p
  have z := norm f p
  have t := total_limit f hk G H
  simp only [p.densities.1,p.densities.2,p.slack_mean f.within.le,
    p.test_average f.within.le] at l u m z t
  obtain ⟨q,hq,hq',test⟩ := l
  exact ⟨⟨excess r G H,q,energy k r G H,higherLoss k r G H,ip r W U,ip r V U,
      ip r V (tail k r G H),ip r J J,ip r J (prod k r G H)⟩,
    lo,hi,hq,hq',pay_nonneg f ls p.toPair,cost_pos f G H,nonneg _ _,
    variance_bound f p,t,test,u,m,z⟩

def Finish (n k r : ℕ) : Prop := ∀ s, ¬ Necessary n k r s

theorem far (f : Frame k r M T) (hk : 3 ≤ k) (ls : LSStatement k r)
    (p : OnLine (k+1) r G H) (lo : eMin (k+1) r + 3/10 ≤ excess r G H)
    (hi : excess r G H < 1) (checked : Finish n k r) : False := by
  obtain ⟨s,h⟩ := reduce f hk ls p lo hi
  exact checked _ h

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionPacket

/- Erdos1020General/SectionFormula.lean -/
section SrcSectionFormula
/-! A formula over abstract arithmetic for the two scalar comparisons.
The last degree is divided by the available lower density. Its two occurrences
are polarized, so two endpoint triples control the entire lower bound. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
open scoped Traces.Pencil.Calc.Arithmetic
open Traces.Pencil.Calc.Arithmetic
variable {α : Type} [Arithmetic α]

structure Factors (α : Type) where
  x : α
  y : α
  b : α
  B : α
  R : α
  d : α
  rho : α
  c : α
  F : α
  theta : α
  xi : α
  beta : α
  keep : α
  drop : α
  tau : α
  phi : α
  zeta : α
  start : α

structure Advice (α : Type) where
  w : α
  gamma : α
  t : α
  dist : α
  prod : α

namespace Factors
variable (a : Factors α)

def params (q : Data α) : Factors α :=
  let x := q.x
  let y := q.y
  let b := q.b
  let B := q.B
  let R := 1-y
  let d := 1-x*y
  let rho := x/d
  let c := x*R/(1-2*x*y)
  let F := 1+x*R
  let theta := (1-B*R)/(1-x*R)
  let beta := B*R+(F-x/B)-2*(x*R)*theta
  ⟨x,y,b,B,R,d,rho,c,F,theta,x*theta,beta,1-rho*(1-B)/B,rho*R,
    x/(1-2*x*y),(1-x)/(2*(7/10)),q.change/b,b*y/(1-y+b*y)+3/10⟩

def pi (e : α) := a.y*a.F*(1-a.b)*(1-(1-a.b)*(1-e))
def q (e : α) := (a.B+(1-a.B)*e/(1+a.rho))/a.b
def base (v : Advice α) (e : α) := a.b*a.q e-(1+a.B*e)*a.zeta+a.x*v.gamma
def mu (e : α) := 1-a.B+(a.B-a.b)*(1-e)
def top (v : Advice α) (e : α) :=
  ((a.b*(1-a.b)+Arithmetic.square (a.B-a.b)*e-Arithmetic.square a.B*a.pi e)/a.b -
    a.mu e * a.zeta - a.base v e)/(a.b*(1-Arithmetic.square a.x))

def hbar (i : α) := a.F*(1-a.b)-a.x*a.R*((1-a.b)*i)

def energyLoss (e i j : α) :=
  let b := a.b
  let Z := (1-a.B)*(1+a.rho)
  let g := 1-4/5-Z
  let m := fun z => g*a.hbar z+a.phi*((1-b)*z)-b*Z
  b*Arithmetic.square Z+(a.hbar j-(1-b)*j)*Arithmetic.square g+(1-b)*j*Arithmetic.square (g+a.phi) -
    (1-e)*m i*m j

def crossFloor (e i j : α) :=
  let A := 1-a.B
  let Z := A*(1+a.rho)
  let w := 7/10
  let p := (1-a.b)*i
  let h := a.hbar j
  let z := Z-A+(1-e)*((1-Z)*h-a.b*Z)+a.keep*a.x*(A-(1-e)*h)
  (2*w*p*z-a.drop*a.x*p*(1-(1-e)*((1-a.b)*j))-Arithmetic.square w*a.tau*a.energyLoss e i j) /
    (2*w*(4/5-a.x*a.keep))

def sideCost (v : Advice α) (e i j : α) :=
  let A := 1-a.B
  let h := 1-a.b
  let p := h*i
  A*h-a.theta*Arithmetic.square h*(1-e) +
    (A*(1-a.x/a.B)*p - a.beta*(p*(1-e)*a.hbar j-v.w*a.crossFloor e i j))/a.F

def polar (v : Advice α) (e i j : α) :=
  let A := 1-a.B
  a.d/a.b*a.sideCost v e i j +
    a.xi*a.zeta*((1-a.b)*(1-e)-A*e) -
    a.xi*(Arithmetic.square A/a.b)*(a.c*(e-a.pi e)/(1-a.c)) -
    (1-a.xi)*a.base v e

def halfLow := a.c*(1-a.x)/2
def halfHigh := a.c*(1+a.x)/2

def price (v : Advice α) (e : α) :=
  let B := a.B
  let b := a.b
  B/(1+a.halfLow) * (a.halfHigh*(v.t*(e-a.pi e)+a.top v e/v.t)/2 +
    a.halfLow*((a.zeta+(B-b)/b)*e-B/b*a.pi e))

def lineMargin (v : Advice α) (e : α) :=
  a.x*(v.gamma-v.dist-v.prod) - a.price v e

def distMargin (v : Advice α) (e : α) :=
  4*a.q e*a.x*v.dist - (Arithmetic.square a.x*a.top v e + (1-e)*Arithmetic.square a.zeta)

def C := 2*(1-a.B)-1
def size (e : α) := (1-a.b)*(1-e)+a.C*e
def normCap :=
  let K := a.size a.start
  Arithmetic.square (Arithmetic.square (1-a.B))*K/(4*Arithmetic.square (Arithmetic.square a.b)*(a.C+K))
def charge := a.theta*Arithmetic.square (1-a.B)/(a.b*(1-a.c)*(1-a.xi))
def prodMargin (v : Advice α) (e : α) :=
  4*a.charge*v.prod*Arithmetic.square (a.q e)*(1-e) - Arithmetic.square ((1-a.B)/a.F)*a.normCap

end Factors

end Erdos1020.Slice.Ordered.Sections
end SrcSectionFormula

/- Erdos1020General/SectionFactors.lean -/
section SrcSectionFactors
/-! The parameters in the real proof and the scalar arithmetic program agree. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

open Traces.Pencil Parameters

def actual (n k r : ℕ) : Factors ℝ where
  x := xParam k
  y := 1/(r:ℝ)
  b := lowWeight (k+1) r
  B := lowWeight k r
  R := R r
  d := gap k r
  rho := rate n r
  c := lo r (n-r)
  F := factor k r
  theta := theta k r
  xi := xi k r
  beta := beta k r
  keep := keep n k r
  drop := dropRate n r
  tau := tau k r
  phi := phi k
  zeta := ((lowWeight k r-lowWeight (k+1) r)/rate n r)/lowWeight (k+1) r
  start := eMin (k+1) r + 3/10

theorem R_eq (hr : 3 ≤ r) : R r = 1 - 1/(r:ℝ) := by
  rw [R,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,sub_div,
    div_self (by positivity : (r:ℝ) ≠ 0)]

theorem rate_eq (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    rate n r = xParam k / gap k r := by
  have a : 0 < 1/(k:ℝ) := by positivity
  have d := rate_pos (by omega) (off_size hk (by omega) pop).2.1
  have e : 1/(k:ℝ) / rate n r = gap k r := inverse_rate hk (by omega) pop
  rw [← e,xParam,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ a.ne']

theorem lo_eq (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    lo r (n-r) = xParam k*R r/gap2 k r := by
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [lo,(off_size hk (by omega) pop).1,Nat.sub_sub,show 1+1=2 from rfl,
    mul_comm (xParam k),mul_div_assoc, xParam,← tau_eq hk hr,R,tau,
    div_mul_div_comm,mul_comm _ (r:ℝ),mul_div_mul_left _ _ rp.ne']

theorem rho_ratio (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    rate n r/(1+rate n r) = xParam k/factor k r := by
  have e := (off_size hk (by omega) pop).1
  have big := Nat.mul_le_mul_right r hk
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have t : 0 < (k:ℝ)*r-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k*r))
  have p := rate_pos (by omega) (off_size hk (by omega) pop).2.1
  have t' : 0 < (r:ℝ)*k-1 := by rwa [mul_comm]
  rw [div_eq_div_iff (by positivity) (factor_pos _ _).ne',rate,e,
    Nat.cast_sub (by omega : 1 ≤ k*r),Nat.cast_mul,Nat.cast_one,xParam,factor,R_eq hr]
  field_simp [t.ne', t'.ne']
  ring

theorem actual_eq (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    actual n k r = Factors.params (Traces.Pencil.Calc.form (exactInputs k r)) := by
  have e := left_eq hk hr
  have q : (exactInputs k r).change = (lowWeight k r-lowWeight (k+1) r)/rate n r := by
    subst n
    rfl
  unfold actual
  rw [← e,← q]
  unfold xi beta keep dropRate kept factor theta
  simp only [rate_eq hk hr pop,lo_eq hk hr pop,tau_eq hk hr,R_eq hr]
  rfl

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionFactors

/- Erdos1020General/SectionCosts.lean -/
section SrcSectionCosts
/-! Center the last-point variance at the most frequent value. Every correction
now carries the vanishing factor 1−e. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem energy_real (A d b e h p s z : ℝ) :
    variance A d (1-b*(1-e)) ((1-e)*h) ((1-e)*p) s z =
    let Z := A*(1+d)
    let g := 1-s-Z
    (1-e)*(b*Z^2+(h-p)*g^2+p*(g+z)^2 -
      (1-e)*(g*h+z*p-b*Z)*(g*h+z*p-b*Z)) := by
  dsimp only [variance,law,center]
  generalize A*(1+d) = Z
  ring

theorem cost_real (A d b e h : ℝ) :
    meanCost A d (1-b*(1-e)) ((1-e)*h) =
    let Z := A*(1+d)
    Z-A+(1-e)*((1-Z)*h-b*Z) := by
  dsimp only [meanCost]
  ring

theorem floor_eq (e i : ℝ) :
    let a := actual n k r
    floorC n k r (densityG k r e) ((1-e)*a.hbar i) ((1-e)*((1-a.b)*i)) =
      (1-e)*a.crossFloor e i i := by
  intro a
  have g : densityG k r e = 1-a.b*(1-e) := by
    change 1-a.b+a.b*e = _
    ring
  rw [g, floorC, energy_real, cost_real]
  let Z := (1-a.B)*(1+a.rho)
  let p := (1-a.b)*i
  let h := a.hbar i
  let z := Z-(1-a.B)+(1-e)*((1-Z)*h-a.b*Z)
  let w : ℝ := 7/10
  change benefit a.x (1-a.B) a.tau a.drop a.keep ((1-e)*a.energyLoss e i i) w z
      ((1-e)*p) ((1-e)*h) / (2*w*(4/5-a.x*a.keep)) =
    (1-e)*((2*w*p*(z+a.keep*a.x*((1-a.B)-(1-e)*h)) -
      a.drop*a.x*p*(1-(1-e)*p) - w^2*a.tau*a.energyLoss e i i)/(2*w*(4/5-a.x*a.keep)))
  unfold benefit
  ring

theorem side_eq (v : Advice ℝ) (e i : ℝ) :
    let a := actual n k r
    side n k r (densityG k r e) (densityH k r e) ((1-e)*((1-a.b)*i)) v.w =
      (1-e)*a.sideCost v e i i := by
  intro a
  have f : factor k r*densityH k r e - 1/(k:ℝ)*R r*((1-e)*((1-a.b)*i)) =
      (1-e)*a.hbar i := by
    change a.F*((1-a.b)*(1-e))-a.x*a.R*((1-e)*((1-a.b)*i)) =
      (1-e)*(a.F*(1-a.b)-a.x*a.R*((1-a.b)*i))
    ring
  dsimp only [side]
  rw [f,floor_eq]
  let A := 1-a.B
  let h := 1-a.b
  let p := h*i
  change A*(h*(1-e)) - a.theta*(h*(1-e))^2 +
      (A*(1-a.x/a.B)*((1-e)*p) -
        a.beta*((1-e)*p*((1-e)*a.hbar i)-v.w*((1-e)*a.crossFloor e i i)))/a.F =
    (1-e)*(A*h-a.theta*h^2*(1-e) +
      (A*(1-a.x/a.B)*p - a.beta*(p*(1-e)*a.hbar i-v.w*a.crossFloor e i i))/a.F)
  ring

theorem slack_eq (e : ℝ) :
    meanU n k r e = -(actual n k r).zeta * (1-e) := by
  dsimp only [actual,meanU]
  ring

end
end Erdos1020.Slice.Ordered.Sections
end SrcSectionCosts
