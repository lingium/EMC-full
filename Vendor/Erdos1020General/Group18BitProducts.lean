module

public import Vendor.Erdos1020General.Group17MarkSpread
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/BitProducts.lean -/
section FileBitProducts
/-! Products of the three types of joint features. A lower success
forces upper acceptance. The same threshold bit occurs in both factors. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m k r : ℕ} {X Y : Row n} {G : Family n} {H : Row n → ℝ}

def plain (f : Row n → ℝ) : Feature n := fun X _ => f X
def hit (g : Row n → ℝ) : Feature n := fun _ y => bit y.2 * g y.1
def tested (m r : ℕ) (G : Family n) (f : Row n → ℝ) : Feature n :=
  fun X y => (upWeight m r * ind G X + lowWeight m r * bit y.2) * f X

theorem product_comm (r : ℕ) (H : Row n → ℝ) (f g : Feature n) :
    productMean r H f g = productMean r H g f := by
  unfold productMean
  simp only [mul_comm (f _ _)]

theorem plain_proj (H f : Row n → ℝ) (hx : X ∈ space r (Fin n)) :
    project r H (plain f) X = f X := by
  have v := flag_total H hx
  unfold project expect plain
  rw [← sum_mul,v,one_mul]

theorem hit_proj (r : ℕ) (H g : Row n → ℝ) :
    project r H (hit g) = nested (r-1) (fun Y => H Y * g Y) := by
  ext X
  rw [project_eq]
  simp [hit,toss,bit,nested]

theorem test_proj (m : ℕ) (G : Family n) (H f : Row n → ℝ) (hx : X ∈ space r (Fin n)) :
    project r H (tested m r G f) X = upperTest m r G H X * f X := by
  have he : (layer (r-1) X).Nonempty :=
    powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hx).2]; omega)
  rw [project_eq,upperTest,blend,nested,add_mul,mul_right_comm (lowWeight _ _),
    mul_assoc (lowWeight _ _),← avg_mul_left,← avg_mul_left,
    ← avg_const he (upWeight m r*ind G X*f X),← avg_add]
  refine avg_congr fun Y _ => ?_
  simp only [tested,toss,bit,↓reduceIte,Bool.false_eq_true]
  ring

theorem product_plain (r : ℕ) (H f : Row n → ℝ) (g : Feature n) :
    productMean r H (plain f) g = ip r f (project r H g) := by
  refine avg_congr fun X _ => ?_
  simp only [plain,project,expect,mul_left_comm _ (f X),← mul_sum]

theorem product_hit (hn : r ≤ n) (H f g : Row n → ℝ) :
    productMean r H (hit f) (hit g) = mean (r-1) (fun Y => H Y * (f Y * g Y)) := by
  rw [product_eq,← JointAvg.lower hn]
  exact JointAvg.congr fun X _ Y _ => by simp [hit,bit,toss]

theorem product_both (o : Pair (m+1) r G H) (hr : 1 ≤ r) (f g : Row n → ℝ) :
    productMean r H (tested m r G f) (hit g) =
      JointAvg r (fun X Y => H Y * (f X * g Y)) := by
  rw [product_eq]
  refine JointAvg.congr fun X hx Y hy => ?_
  have h := flag_le o hr hx hy
  by_cases a : X ∈ G
  · simp [toss,hit,bit,tested,ind,a,weight_sum]
  have z : H Y = 0 := le_antisymm (by simpa [ind,a] using h) (o.range Y).1
  simp [toss,hit,bit,z]

theorem product_test (o : Pair (m+1) r G H) (hr : 1 ≤ r) (f g : Row n → ℝ) :
    productMean r H (tested m r G f) (tested m r G g) =
      JointAvg r (fun X Y => (H Y + (upWeight m r)^2 * (ind G X - H Y)) * (f X * g X)) := by
  rw [product_eq]
  refine JointAvg.congr fun X hx Y hy => ?_
  have h := flag_le o hr hx hy
  by_cases a : X ∈ G
  · simp [toss,tested,bit,ind,a,weight_sum]
    ring
  have z : H Y = 0 := le_antisymm (by simpa [ind,a] using h) (o.range Y).1
  simp [toss,tested,bit,z,ind,a]

theorem product_restore (o : Pair (m+1) r G H) (hr : 1 ≤ r) (hn : r ≤ n)
    {ι : Type*} [DecidableEq ι] (g : Row n → ℝ) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    productMean r H (tested m r G (powers c d p)) (hit g) =
      mean (r-1) (fun Y => H Y * g Y * restore univ (r-1) c d p (fun _ => 0) Y) := by
  rw [product_both o hr,← lifted_full hr hn (fun Y => H Y * g Y)]
  exact JointAvg.congr fun _ _ _ _ => by ring

end Erdos1020.Slice.Traces
end
end FileBitProducts

/- Erdos1020General/BitLinear.lean -/
section FileBitLinear
/-! Spectral entries involving an affine feature are its covariances.
The projection of the blend fixes the raw moments with one local power. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {G : Family n} {H f g : Row n → ℝ} {M T : Row n}

theorem gram_right (hr : 1 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    linearGram r f g = ip r (linPart r f) g := by
  rw [scalar_gram hr hn]
  unfold linPart
  have a : ip r (lin (coeff r f)) g = ip r g (lin (coeff r f)) := comm _ _ _
  rw [a,arbitrary_linear hr hn,lin,sum_coeff,mul_zero,zero_add]

theorem gram_lin (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) (u : Fin n → ℝ) :
    linearGram r f (lin u) = cov r f (lin u) := by
  have a := ((van_rest hr (show r < Fintype.card (Fin n) by simpa) f).lin_mul u).mean (by decide)
  rw [gram_right hr hn,cov]
  unfold rest at a
  simp only [sub_mul,avg_sub,avg_mul_left] at a
  unfold ip dot mean space
  unfold mean space at a
  linarith only [a]

theorem disjoint_lin (hr : 1 ≤ r) (hn : 2*r ≤ n) (f : Row n → ℝ) (u : Fin n → ℝ) :
    ip r (D r f) (lin u) = cov r f (lin u) := by
  have a := ((van_Drest hr (show 2*r ≤ Fintype.card (Fin n) by simpa) f).lin_mul u).mean (by decide)
  rw [← gram_lin hr (by omega),gram_right hr (by omega)]
  unfold Drest at a
  simp only [sub_zero,sub_mul,avg_sub,sub_eq_zero] at a
  exact a

theorem Frame.gram_test (p : Frame m r M T) (G : Family n) (H f : Row n → ℝ) :
    linearGram r (upperTest m r G H) f =
      lowWeight (m+1) r * cov r f (lin (label m r G H)) := by
  have h := p.hr
  have e : mean r (lin (label m r G H)) = 0 := by
    rw [linear_mean p.within.le,lin,label_zero,mul_zero]
  rw [gram_right (by omega) p.within,cov,e,mul_zero,sub_zero]
  have z : linPart r (upperTest m r G H) =
      fun X => lowWeight (m+1) r * lin (label m r G H) X :=
    funext (label_lin p.hm (by omega) _ _)
  rw [z,ip,scale,ip,comm _ f]

theorem Frame.raw_power (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (j : ℕ) :
    let c := label m r G H
    ip r (upperTest m r G H) (power c j) =
      mean r (upperTest m r G H)*inflation n r*powMass (kap n r) univ c j +
      lowWeight (m+1) r*powMass (kap n r) univ c (j+1) := by
  have h := p.hr
  have hm := p.hm
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  intro c
  change ip r (upperTest m r G H) (lin (fun i => c i^j)) = _
  rw [arbitrary_linear (by omega) p.within,lin,powMass,powMass]
  have e (i) : coeff r (upperTest m r G H) i = lowWeight (m+1) r*c i :=
    (mul_div_cancel₀ _ b.ne').symm
  simp_rw [e,mul_left_comm _ (lowWeight (m+1) r),← mul_sum,pow_succ,
    ← inflate_kap (show 1 ≤ r by omega) p.within]
  ring

theorem Frame.raw_gain (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (j : ℕ) :
    let c := label m r G H
    ip r (ind G) (power c j) =
      (mean r (upperTest m r G H)*inflation n r*powMass (kap n r) univ c j +
        lowWeight (m+1) r*powMass (kap n r) univ c (j+1) -
        lowWeight m r * ip r (nested (r-1) H) (power c j))/upWeight m r := by
  have h := p.hr
  intro c
  rw [← p.raw_power G H j,eq_div_iff (up_pos p.hm (by omega : 2 ≤ r)).ne']
  unfold upperTest blend ip dot
  simp only [add_mul,mul_assoc,avg_add,avg_mul_left]
  ring

end Erdos1020.Slice.Traces
end
end FileBitLinear

/- Erdos1020General/BitForms.lean -/
section FileBitForms
/-! Spectral matrices can use any versions of conditional means
agreeing on the upper layer. This removes all off-layer conventions. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {ι : Type*} [Fintype ι]
variable {M T : Row n} {G : Family n} {H f g f' g' : Row n → ℝ}

def Same (r : ℕ) (f g : Row n → ℝ) := ∀ X ∈ space r (Fin n), f X = g X

theorem Same.mean (a : Same r f f') : Slice.mean r f = Slice.mean r f' := avg_congr a

theorem Same.ip (a : Same r f f') (b : Same r g g') :
    Slice.ip r f g = Slice.ip r f' g' :=
  avg_congr fun X hx => congrArg₂ (· * ·) (a X hx) (b X hx)

theorem Same.coeff (a : Same r f f') : EMC.coeff r f = EMC.coeff r f' := by
  ext i
  have t := a.ip (g := atLabel i) (g' := atLabel i) (fun _ _ => rfl)
  have w := a.mean
  unfold Slice.ip dot space at t
  unfold Slice.mean space at w
  unfold EMC.coeff
  unfold atLabel at t
  rw [t,w]

theorem Same.gram (a : Same r f f') (b : Same r g g') :
    linearGram r f g = linearGram r f' g' := by
  unfold linearGram linPart
  rw [a.coeff,b.coeff]

theorem Same.disjoint (a : Same r f f') : D r f = D r f' := by
  ext X
  rw [D,D,a.mean]
  have e : K r univ f X = K r univ f' X :=
    avg_congr fun Y hy => a Y (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩)
  rw [e]

def jointResidual (r : ℕ) (H : Row n → ℝ) (F : ι → Feature n)
    (q : ι → Row n → ℝ) (i j : ι) :=
  productMean r H (F i) (F j) - mean r (q i) * mean r (q j) - linearGram r (q i) (q j)

theorem Frame.feature_band (p : Frame m r M T) (o : Pair (m+1) r G H)
    (F : ι → Feature n) (q : ι → Row n → ℝ)
    (e : ∀ i, Same r (project r H (F i)) (q i)) :
    MatrixBand (lo r (n-r)) (hi r (n-r)) (jointResidual r H F q) (W r q) (Z r q) := by
  let f := fun i => project r H (F i)
  have a : jointResidual r H F f = jointResidual r H F q := by
    ext i j
    rw [jointResidual,jointResidual,(e i).mean,(e j).mean,(e i).gram (e j)]
  have b : W r f = W r q := by
    ext i j
    rw [W,W,(e i).disjoint,(e i).gram (e j)]
    exact congrArg (· - linearGram r (q i) (q j)) (Same.ip (fun _ _ => rfl) (e j))
  have c : Z r f = Z r q := by
    ext i j
    rw [Z,Z,(e i).disjoint,(e j).disjoint,(e i).gram (e j)]
  rw [← a,← b,← c]
  exact p.flag_band o F

theorem project_plain (r : ℕ) (H f : Row n → ℝ) : Same r (project r H (plain f)) f :=
  fun _ hx => plain_proj H f hx

theorem project_test (m r : ℕ) (G : Family n) (H f : Row n → ℝ) :
    Same r (project r H (tested m r G f)) (fun X => upperTest m r G H X * f X) :=
  fun _ hx => test_proj m G H f hx

theorem project_test_one (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    Same r (project r H (tested m r G (fun _ => 1))) (upperTest m r G H) := by
  intro X hx
  rw [test_proj _ _ _ _ hx,mul_one]

theorem project_hit_one (r : ℕ) (H : Row n → ℝ) :
    project r H (hit (fun _ => 1)) = nested (r-1) H := by simp [hit_proj]

end Erdos1020.Slice.Traces
end
end FileBitForms

/- Erdos1020General/BitJoint.lean -/
section FileBitJoint
/-! The twelve joint directions in the order used in the certificates.
The two tests may keep any chosen sublist. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {ι : Type*} [Fintype ι]
variable {M T : Row n} {G : Family n} {H : Row n → ℝ}

inductive Direction (n : ℕ) where
  | p (f : Row n → ℝ)
  | t (f : Row n → ℝ)
  | h (f : Row n → ℝ)

def Direction.onFlag (a : Direction n) (m r : ℕ) (G : Family n) : Feature n :=
  match a with
  | .p f => plain f
  | .t f => tested m r G f
  | .h f => hit f

def Direction.onRow (a : Direction n) (m r : ℕ) (G : Family n) (H : Row n → ℝ) : Row n → ℝ :=
  match a with
  | .p f => f
  | .t f => fun X => upperTest m r G H X*f X
  | .h f => nested (r-1) (fun Y => H Y*f Y)

theorem Direction.agree (a : Direction n) (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    Same r (project r H (a.onFlag m r G)) (a.onRow m r G H) := by
  cases a with
  | p f => exact project_plain _ _ _
  | t f => exact project_test m r G H f
  | h f =>
    rw [onFlag,onRow,hit_proj]
    exact fun _ _ => rfl

def directions (c : Fin n → ℝ) : Fin 12 → Direction n :=
  ![.p (lin c),.p (power c 2),.p (power c 3),.t (fun _ => 1),
    .h (fun _ => 1),.h (lin c),.h (fun Y => lin c Y^2),.t (lin c),
    .t (power c 2),.t (power c 3),.h (power c 2),.t (fun X => lin c X^2)]

def jointRows (m r : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin 12) :=
  (directions (label m r G H) i).onRow m r G H

def jointFlags (m r : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin 12) :=
  (directions (label m r G H) i).onFlag m r G

def keepLinear : Fin 11 → Fin 12 := ![0,1,2,4,5,6,7,8,9,10,11]
def keepBand : Fin 9 → Fin 12 := ![3,4,5,6,7,8,9,10,11]

theorem joint_first (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    let q := jointRows m r G H
    Positive (fun i j => linearGram r (q (keepLinear i)) (q (keepLinear j))) :=
  first_gram r (fun i => jointRows m r G H (keepLinear i))

theorem Frame.joint_tests (p : Frame m r M T) (o : Pair (m+1) r G H) :
    let f := fun i => jointFlags m r G H (keepBand i)
    let q := fun i => jointRows m r G H (keepBand i)
    let a := jointResidual r H f q
    Positive (fun i j => W r q i j + lo r (n-r)*a i j) ∧
    Positive (fun i j => hi r (n-r)*a i j - W r q i j) :=
  (p.feature_band o (fun i => jointFlags m r G H (keepBand i))
    (fun i => jointRows m r G H (keepBand i))
      (fun i => (directions (label m r G H) (keepBand i)).agree m r G H)).two

theorem row_test (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    jointRows m r G H 3 = upperTest m r G H := by
  change (fun X => upperTest m r G H X * 1) = _
  simp

theorem row_hit (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    jointRows m r G H 4 = nested (r-1) H := by
  change nested (r-1) (fun Y => H Y * 1) = _
  simp

theorem Frame.row_first (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (i : Fin 12) :
    let q := jointRows m r G H
    linearGram r (q 3) (q i) = lowWeight (m+1) r * cov r (q i) (q 0) := by
  dsimp only
  rw [row_test]
  exact p.gram_test _ _ _

theorem Frame.row_move (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (i : Fin 12) :
    let q := jointRows m r G H
    ip r (D r (q 3)) (q i) = lowWeight (m+1) r *
      (ip r (slack m r G H) (q i) - avgSlack m r G H * mean r (q i)) ∧
    ip r (D r (q 4)) (q i) = ip r (secondField r H) (q i) := by
  have hr := p.hr
  dsimp only
  rw [row_test,row_hit,← second_eq p.within.le]
  refine ⟨?_,rfl⟩
  unfold ip EMC.Spec.dot mean
  simp_rw [D_test p.hm (show 2 ≤ r by omega),mul_assoc,sub_mul,avg_mul_left,avg_sub,avg_mul_left]

end Erdos1020.Slice.Traces
end
end FileBitJoint

/- Erdos1020General/BaseForms.lean -/
section FileBaseForms
/-! Reconstruction of the two-feature covariance and linear forms
with a single unknown for the lower projection. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def active (r : ℕ) (G : Family n) (H : Row n → ℝ) : Fin 2 → Row n → ℝ :=
  ![ind G,nested (r-1) H]

theorem Frame.base_band (p : Frame m r M T) (o : Pair (m+1) r G H) :
    let F := active r G H
    MatrixBand (lo r (n-r)) (hi r (n-r)) (newVar r F 1 (liftedVar m r H)) (W r F) (Z r F) := by
  have room : 2*r ≤ n := p.room.trans (by simpa using card_le_univ T)
  exact one_larger p.hr room (active r G H) 1 (p.lift_bound o)

theorem cov_self (r : ℕ) (G : Family n) :
    cov r (ind G) (ind G) = mean r (ind G)*(1-mean r (ind G)) := by
  have e : ip r (ind G) (ind G) = mean r (ind G) := by
    refine avg_congr fun X _ => ?_
    unfold ind
    split <;> norm_num
  rw [cov,e,mul_sub,mul_one]

theorem Frame.cov_base (p : Frame m r M T) (o : Pair (m+1) r G H) :
    cov r (ind G) (nested (r-1) H) = mean (r-1) H*(1-mean r (ind G)) := by
  have e : ip r (ind G) (nested (r-1) H) = mean r (nested (r-1) H) := by
    refine avg_congr fun X hx => ?_
    have hr := p.hr
    have t := o.lift (by omega) hx
    by_cases u : X ∈ G
    · simp [ind,u]
    simp only [ind,ite_eq_right u] at t ⊢
    rw [zero_mul]
    exact le_antisymm t.1 t.2
  rw [cov,e,lower_identity p.within.le]
  ring

theorem Frame.base_cross (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let V := nested (r-1) H
    linearGram r (ind G) V =
      (lowWeight (m+1) r * ip r V (lin (label m r G H)) -
        lowWeight m r * linearGram r V V)/upWeight m r := by
  have hr := p.hr
  have e := p.gram_test G H (nested (r-1) H)
  have z : mean r (lin (label m r G H)) = 0 := by
    rw [linear_mean p.within.le,lin,label_zero,mul_zero]
  rw [cov,z,mul_zero,sub_zero] at e
  intro V
  rw [eq_div_iff (up_pos p.hm (by omega : 2 ≤ r)).ne',← e]
  unfold linearGram
  rw [upperTest,lin_blend]
  unfold V ip
  rw [EMC.Spec.add,scale,scale]
  ring

theorem Frame.base_top (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let a := upWeight m r
    let b := lowWeight m r
    let V := nested (r-1) H
    linearGram r (ind G) (ind G) =
      (lowWeight (m+1) r^2 * energy m r G H - 2*a*b*linearGram r (ind G) V
        - b^2 * linearGram r V V)/a^2 := by
  have hr := p.hr
  have a := up_pos p.hm (by omega : 2 ≤ r)
  dsimp only
  rw [eq_div_iff (pow_ne_zero _ a.ne'),← scaled_energy p.hm (by omega) p.within,
    upperTest,gram_blend]
  ring

theorem Frame.base_energy (p : Frame m r M T) (o : Pair (m+1) r G H) :
    let a := upWeight m r
    let b := lowWeight m r
    let g := mean r (ind G)
    let h := mean (r-1) H
    lowWeight (m+1) r^2 * energy m r G H ≤
      a^2*(g*(1-g)) + 2*a*b*(h*(1-g)) + b^2*liftedVar m r H := by
  have hr := p.hr
  have hn := p.within.le
  let V := nested (r-1) H
  have h := p.lift_bound o
  rw [cov,lower_identity hn] at h
  dsimp only
  rw [← scaled_energy p.hm (by omega) p.within]
  refine (linear_size (by omega) p.within _).2.trans ?_
  rw [cov,test_mean hn,upperTest,o.blend_square (by omega) hn,Score]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (lowWeight m r))]

end Erdos1020.Slice.Traces
end
end FileBaseForms

/- Erdos1020General/BaseFields.lean -/
section FileBaseFields
/-! Recover the disjoint and squared disjoint forms from the two
observable fields. The symmetry identity removes a duplicate moment. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n}

theorem mean_D (hn : 2*r ≤ n) (f : Row n → ℝ) : mean r (D r f) = 0 := by
  have h : mean r (K r univ f) = mean r f :=
    avg_disj_marginal _ _ _ (by rw [card_univ,Fintype.card_fin]; omega) _
  have g : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)
  change avg (space r (Fin n)) (fun X => D r f X) = 0
  unfold mean at h
  simp only [D,mean,div_eq_mul_inv,avg_mul_right,avg_sub,avg_const g,h,sub_self,zero_mul]

theorem Frame.room_all (p : Frame m r M T) : 2*r ≤ n :=
  p.room.trans (by simpa using card_le_univ T)

theorem Frame.mean_U (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    mean r (slack m r G H) = avgSlack m r G H := by
  have hr := p.hr
  have hm := p.hm
  have e := mean_D p.room_all (upperTest m r G H)
  have he : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by
    rw [card_univ,Fintype.card_fin]; exact p.within.le)
  change avg (space r (Fin n)) (fun X => D r (upperTest m r G H) X) = 0 at e
  simp_rw [D_test p.hm (show 2 ≤ r by omega),avg_mul_left,avg_sub,avg_const he] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (low_pos (by omega) (by omega)).ne')

theorem Frame.mean_J (p : Frame m r M T) (H : Row n → ℝ) :
    mean r (secondField r H) = 0 := by
  rw [second_eq p.within.le,mean_D p.room_all]

theorem Frame.field_upper (p : Frame m r M T) (G : Family n) (H f : Row n → ℝ) :
    ip r (D r (ind G)) f =
      (lowWeight (m+1) r * (ip r (slack m r G H) f - avgSlack m r G H * mean r f) -
        lowWeight m r * ip r (secondField r H) f)/upWeight m r := by
  have hr := p.hr
  rw [eq_div_iff (up_pos p.hm (by omega : 2 ≤ r)).ne']
  unfold ip dot mean
  simp only [← avg_mul_left,← avg_mul_right,← avg_sub]
  refine avg_congr fun X _ => ?_
  rw [D_upper p.hm (by omega) p.within.le G H,mul_right_comm,
    div_mul_cancel₀ _ (up_pos p.hm (by omega : 2 ≤ r)).ne']
  ring

theorem Frame.field_gain (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let V := nested (r-1) H
    ip r (secondField r H) (ind G) =
      (lowWeight (m+1) r * (ip r (slack m r G H) V - avgSlack m r G H * mean (r-1) H) -
        lowWeight m r * ip r (secondField r H) V)/upWeight m r := by
  have hr := p.hr
  dsimp only
  rw [second_eq p.within.le,D_symmetric (by omega) p.within (nested (r-1) H),
    p.field_upper G H,lower_identity p.within.le,second_eq p.within.le]

theorem Frame.field_mixed (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let J := secondField r H
    ip r (D r (ind G)) J =
      (lowWeight (m+1) r * ip r (slack m r G H) J -
        lowWeight m r * ip r J J)/upWeight m r := by
  dsimp only
  rw [p.field_upper G H,p.mean_J,mul_zero,sub_zero]

theorem Frame.field_centered (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let U := slack m r G H
    let V := D r (upperTest m r G H)
    ip r V V = lowWeight (m+1) r ^ 2 * (ip r U U - avgSlack m r G H ^ 2) := by
  have hr := p.hr
  have h := centered_square p.within.le (slack m r G H)
  rw [cov,p.mean_U,← sq] at h
  dsimp only
  rw [← h,ip,dot,← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [D_test p.hm (by omega)]
  ring

theorem Frame.field_square (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let U := slack m r G H
    let V := D r (ind G)
    let J := secondField r H
    let a := upWeight m r
    let b := lowWeight m r
    ip r V V =
      (lowWeight (m+1) r ^ 2 * (ip r U U - avgSlack m r G H ^ 2) -
        2*a*b*ip r V J - b^2 * ip r J J)/a^2 := by
  have hr := p.hr
  dsimp only
  rw [eq_div_iff (pow_ne_zero _ (up_pos p.hm (by omega : 2 ≤ r)).ne'),← p.field_centered G H,
    second_eq p.within.le]
  unfold upperTest blend ip dot
  simp only [D_add,← avg_mul_left,← avg_mul_right,← avg_sub]
  refine avg_congr fun X _ => ?_
  ring

end Erdos1020.Slice.Traces
end
end FileBaseFields

/- Erdos1020General/SampleDistinct.lean -/
section FileSampleDistinct
/-! Sums over ordered distinct labels. Including a prescribed subset
costs one falling-factorial probability, even when the sample is too
small and the probability vanishes. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Sampling
variable {n s : ℕ} {S A X : Row n} {i j : Fin n}

def distinct (c : Fin n → ℝ) : List ℕ → Row n → ℝ
  | [], _ => 1
  | d :: p, V => ∑ i ∈ V, c i^d * distinct c p (V.erase i)

theorem swap (c : Fin n → ℝ) (a b : ℕ) (p : List ℕ) (S : Row n) :
    distinct c (a :: b :: p) S = distinct c (b :: a :: p) S := by
  simp only [distinct,mul_sum]
  have h (i j) : i ∈ S ∧ j ∈ S.erase i ↔ j ∈ S ∧ i ∈ S.erase j := by
    simp only [mem_erase]
    constructor <;> rintro ⟨u,v,w⟩ <;> exact ⟨w,Ne.symm v,u⟩
  rw [sum_comm' (t' := S) (s' := fun j => S.erase j) (fun i j => (h i j).trans and_comm)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [erase_right_comm,mul_left_comm]

def prescribed (c : Fin n → ℝ) (p : List ℕ) (A X : Row n) :=
  if A ⊆ X then distinct c p (X \ A) else 0

theorem prescribe (sub : X ⊆ S) (c : Fin n → ℝ) (p : List ℕ) (A : Row n) (d : ℕ) :
    prescribed c (d :: p) A X =
      ∑ i ∈ S \ A, c i^d * prescribed c p (insert i A) X := by
  by_cases a : A ⊆ X
  · rw [prescribed,ite_eq_left a,distinct]
    simp only [prescribed,insert_subset_iff,a,and_true,mul_ite,mul_zero,← sum_filter]
    have h : (S \ A).filter (· ∈ X) = X \ A := by
      ext i
      simp only [mem_filter,mem_sdiff]
      exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨sub z.1,z.2⟩,z.1⟩⟩
    rw [h]
    refine sum_congr rfl fun i _ => ?_
    have e : (X \ A).erase i = X \ insert i A := by
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase,not_or]
      tauto
    rw [e]
  simp [prescribed,insert_subset_iff,a]

theorem specified_mean (hs : s ≤ S.card) (c : Fin n → ℝ) (p : List ℕ) (sub : A ⊆ S) :
    avg (layer s S) (prescribed c p A) =
      inclusionProb S.card s (A.card+p.length) * distinct c p (S \ A) := by
  induction p generalizing A with
  | nil =>
    unfold prescribed
    simpa [distinct,inclusionProb] using avg_subset s sub hs
  | cons d p ih =>
    have e := avg_congr (A := layer s S)
      (fun X hx => prescribe (mem_powersetCard.mp hx).1 c p A d)
    refine e.trans ?_
    rw [K5M2.avg_sum_fn (layer s S) (S \ A)
      (fun i X => c i^d * prescribed c p (insert i A) X),distinct,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨v,u⟩ := mem_sdiff.mp hi
    have h : (S \ A).erase i = S \ insert i A := by
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase,not_or]
      tauto
    rw [avg_mul_left,ih (insert_subset v sub),card_insert_of_notMem u,List.length_cons,h,
      show A.card+1+p.length = A.card+(p.length+1) by omega,mul_left_comm]

theorem distinct_mean (hs : s ≤ S.card) (c : Fin n → ℝ) (p : List ℕ) :
    avg (layer s S) (distinct c p) = inclusionProb S.card s p.length * distinct c p S := by
  have h := specified_mean hs c p (empty_subset S)
  unfold prescribed at h
  simpa using h

end Erdos1020.Slice.Traces.Sampling
end
end FileSampleDistinct

/- Erdos1020General/SampleCollision.lean -/
section FileSampleCollision
/-! Add one power sum to a product over distinct labels. A collision
merges its exponent with exactly one old exponent. Lists retain the
multiplicities of all such choices. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Sampling
variable {n : ℕ} {α β : Type*}

def total (p : List α) (f : α → ℝ) := (p.map f).sum

@[simp] theorem total_nil (f : α → ℝ) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (p : List α) (f : α → ℝ) :
    total (x :: p) f = f x + total p f := by simp [total]

theorem total_congr {f g : α → ℝ} (p : List α) (h : ∀ i ∈ p, f i = g i) :
    total p f = total p g := by rw [total,total,List.map_congr_left h]

theorem total_map (p : List α) (f : α → β) (g : β → ℝ) :
    total (p.map f) g = total p (fun x => g (f x)) := by simp [total,Function.comp_def]

theorem total_bind (p : List α) (f : α → List β) (g : β → ℝ) :
    total (p.flatMap f) g = total p (fun x => total (f x) g) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.flatMap_cons,total_cons,← ih]
    simp [total]

theorem total_scale (p : List α) (f : α → ℝ) (b : ℝ) :
    b * total p f = total p (fun x => b*f x) := by
  induction p with
  | nil => simp
  | cons a p ih => rw [total_cons,mul_add,ih,total_cons]

theorem sum_total (T : Finset β) (p : List α) (f : β → α → ℝ) :
    (∑ i ∈ T, total p (f i)) = total p (fun a => ∑ i ∈ T, f i a) := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [total_cons,sum_add_distrib,ih]

theorem avg_total (T : Finset β) (p : List α) (f : β → α → ℝ) :
    avg T (fun i => total p (f i)) = total p (fun a => avg T (fun i => f i a)) := by
  simp only [avg,sum_total,div_eq_inv_mul,total_scale]

def merge (a : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | b :: p => ((a+b) :: p) :: (merge a p).map (List.cons b)

theorem merge_length (a : ℕ) (p : List ℕ) : ∀ q ∈ merge a p, q.length = p.length := by
  induction p with
  | nil => simp [merge]
  | cons b p ih =>
    intro q hq
    rw [merge,List.mem_cons] at hq
    rcases hq with rfl | v
    · rfl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp v
    simp [ih q hq]

theorem collision (c : Fin n → ℝ) (a : ℕ) (p : List ℕ) (S : Row n) :
    power c a S * distinct c p S =
      distinct c (a :: p) S + total (merge a p) (fun q => distinct c q S) := by
  induction p generalizing S with
  | nil => simp [distinct,power,merge]
  | cons b p ih =>
    rw [swap c a b,merge,total_cons,total_map]
    simp only [distinct]
    rw [mul_sum,← sum_total S (merge a p)
      (fun i q => c i^b * distinct c q (S.erase i)),← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e : power c a S = c i^a + power c a (S.erase i) := by
      rw [power_erase hi]; ring
    rw [e,mul_left_comm (_ + _),add_mul,ih,
      ← total_scale (merge a p) (fun q => distinct c q (S.erase i)) (c i^b),pow_add]
    simp only [distinct]
    ring

end Erdos1020.Slice.Traces.Sampling
end
end FileSampleCollision

/- Erdos1020General/SampleLaw.lean -/
section FileSampleLaw
/-! A recursive alternative to partition inversion in the sampling
calculation. The formula only needs the sizes and population powers. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Sampling
variable {n s : ℕ} {S : Row n}

def occupy : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: p => (occupy p).flatMap (fun q => (a :: q) :: merge a q)

def monomial (c : Fin n → ℝ) (p : List ℕ) (X : Row n) :=
  (p.map (fun d => power c d X)).prod

theorem expansion (c : Fin n → ℝ) (p : List ℕ) (X : Row n) :
    monomial c p X = total (occupy p) (fun q => distinct c q X) := by
  induction p with
  | nil => simp [monomial,occupy,distinct]
  | cons a p ih =>
    have e : monomial c (a :: p) X = power c a X * monomial c p X := by
      simp only [monomial,List.map_cons,List.prod_cons]
    rw [e,ih,total_scale,occupy,total_bind]
    refine total_congr _ fun q _ => ?_
    rw [total_cons,collision]

/-- Invert the collision identity. The recursion depth only needs to
be the length of the list of occupied labels. -/
def inject (P : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, a :: p => P a * inject P k p - total (merge a p) (inject P k)

theorem inject_works (c : Fin n → ℝ) (S : Row n) (k : ℕ) (p : List ℕ) (hp : p.length ≤ k) :
    inject (fun d => power c d S) k p = distinct c p S := by
  induction k generalizing p with
  | zero =>
    have h : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [h,inject,distinct]
  | succ k ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      have t : p.length ≤ k := Nat.le_of_succ_le_succ hp
      have e : total (merge a p) (inject (fun d => power c d S) k) =
          total (merge a p) (fun q => distinct c q S) :=
        total_congr _ fun q hq => ih q (by rw [merge_length a p q hq]; exact t)
      rw [inject,ih p t,e,collision,add_sub_cancel_right]

def draw (s N : ℕ) (P : ℕ → ℝ) (p : List ℕ) : ℝ :=
  total (occupy p) fun q => inclusionProb N s q.length * inject P q.length q

theorem sample (hs : s ≤ S.card) (c : Fin n → ℝ) (p : List ℕ) :
    avg (layer s S) (monomial c p) =
      draw s S.card (fun d => power c d S) p := by
  rw [avg_congr (fun X _ => expansion c p X),avg_total (layer s S) (occupy p)
    (fun X q => distinct c q X),draw]
  refine total_congr _ fun q _ => ?_
  rw [inject_works c S _ _ le_rfl]
  exact distinct_mean hs c q

theorem sample_product {ι : Type*} (hs : s ≤ S.card) (c : Fin n → ℝ)
    (d : ι → ℕ) (p : Finset ι) :
    avg (layer s S) (powers c d p) =
      draw s S.card (fun j => power c j S) (p.toList.map d) := by
  rw [← sample hs]
  refine avg_congr fun X _ => ?_
  simp only [monomial,List.map_map,prod_map_toList,Function.comp_def,powers]

theorem off (T X : Row n) (c : Fin n → ℝ) (p : List ℕ)
    (hx : X ⊆ T) (hs : s ≤ (T \ X).card) :
    K s T (monomial c p) X =
      draw s (T.card-X.card) (fun d => power c d T-power c d X) p := by
  rw [K,sample hs,card_sdiff_of_subset hx]
  simp_rw [power_diff hx]

end Erdos1020.Slice.Traces.Sampling
end
end FileSampleLaw

/- Erdos1020General/SampleFields.lean -/
section FileSampleFields
/-! Disjoint power expectations against U or J. In the covariance the
entire term with no local factors may be dropped before division by
the first disjoint rate. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Sampling
variable {n m r : ℕ} {M T : Row n}

theorem centre (hn : r ≤ n) (f g : Row n → ℝ) (a b : ℝ) :
    cov r f (fun X => (g X-a)/b) = (ip r g f - mean r g * mean r f)/b := by
  have he : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; exact hn)
  rw [cov,ip,comm _ f,ip]
  simp only [mean,dot,div_eq_mul_inv,sub_mul,mul_right_comm _ b⁻¹,
    avg_mul_right,avg_mul_left,avg_sub,avg_const he]
  ring

theorem D_cov (hr : 2 ≤ r) (hn : 2*r ≤ n) (f g : Row n → ℝ) (a : ℝ) :
    ip r (D r f) g = -cov r f (fun X => (K r univ g X-a)/rate n r) := by
  have h : mean r (K r univ g) = mean r g :=
    avg_disj_marginal _ _ _ (by rw [card_univ,Fintype.card_fin]; omega) _
  rw [D_symmetric hr (by omega),centre (by omega),h,← neg_div,eq_div_iff
    (rate_pos hr (by omega : r < n)).ne',mul_comm, D_pair hr (by omega)]
  ring

def offMoment (r : ℕ) (c : Fin n → ℝ) (q : List ℕ) (X : Row n) :=
  draw r (n-r) (fun d => power c d univ - power c d X) q

def shiftedOff (r : ℕ) (c : Fin n → ℝ) (q : List ℕ) (X : Row n) :=
  (offMoment r c q X - draw r (n-r) (fun d => power c d univ) q) / rate n r

theorem D_sample (hr : 2 ≤ r) (hn : 2*r ≤ n) (f : Row n → ℝ) (c : Fin n → ℝ) (q : List ℕ) :
    ip r (D r f) (monomial c q) = -cov r f (shiftedOff r c q) := by
  let a := draw r (n-r) (fun d => power c d univ) q
  have h : Same r (fun X => (K r univ (monomial c q) X - a)/rate n r) (shiftedOff r c q) := by
    intro X hx
    have sz := (mem_powersetCard.mp hx).2
    have v : r ≤ (univ \ X).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,sz]; omega
    dsimp only
    rw [off _ _ c q (subset_univ _) v,card_univ,Fintype.card_fin,sz]
    rfl
  rw [D_cov hr hn _ _ a,cov,cov,h.mean,Same.ip (f := f) (f' := f) (fun _ _ => rfl) h]

theorem field_U (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (c : Fin n → ℝ) (q : List ℕ) :
    ip r (slack m r G H) (monomial c q) =
      avgSlack m r G H * mean r (monomial c q) -
        cov r (upperTest m r G H) (shiftedOff r c q)/lowWeight (m+1) r := by
  have hr := p.hr
  have hm := p.hm
  have e := D_sample (by omega) p.room_all (upperTest m r G H) c q
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  unfold ip dot at e
  simp_rw [D_test p.hm (show 2 ≤ r by omega),mul_assoc,sub_mul,avg_mul_left,avg_sub,avg_mul_left] at e
  apply mul_left_cancel₀ b.ne'
  rw [mul_sub,mul_div_cancel₀ _ b.ne']
  unfold ip dot mean
  linarith only [e]

theorem field_J (p : Frame m r M T) (H : Row n → ℝ) (c : Fin n → ℝ) (q : List ℕ) :
    ip r (secondField r H) (monomial c q) =
      -cov r (nested (r-1) H) (shiftedOff r c q) := by
  have hr := p.hr
  rw [second_eq p.within.le,D_sample (by omega) p.room_all]

end Erdos1020.Slice.Traces.Sampling
end
end FileSampleFields

/- Erdos1020General/DrawSwap.lean -/
section FileDrawSwap
/-! A direct comparison with replacement via a single duplicate.
Deleting i and duplicating j is paired with the reverse change. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s : ℕ} {S X : Row n} {c : Fin n → ℝ} {φ : ℝ → ℝ} {pos : Prop}

/-- Only the midpoint needs to be nonnegative for the third power. -/
def Mid (pos : Prop) (φ : ℝ → ℝ) : Prop :=
  ∀ x t, (pos → 0 ≤ x) → 2*φ x ≤ φ (x-t)+φ (x+t)

theorem Mid.shift (h : Mid pos φ) {a : ℝ} (ha : pos → 0 ≤ a) : Mid pos (fun x => φ (a+x)) := by
  intro x t hx
  simpa only [add_sub_assoc,add_assoc] using h (a+x) t (fun p => add_nonneg (ha p) (hx p))

theorem duplicate_sum (h : Mid pos φ) (hc : pos → ∀ i ∈ X, 0 ≤ c i) :
    (∑ i ∈ X, ∑ _j ∈ X.erase i, φ (lin c X)) ≤
      ∑ i ∈ X, ∑ j ∈ X.erase i, φ (c j+lin c (X.erase i)) := by
  let f (i j : Fin n) := φ (c j + lin c (X.erase i))
  have e : (∑ i ∈ X, ∑ j ∈ X.erase i, f j i) = ∑ i ∈ X, ∑ j ∈ X.erase i, f i j := by
    refine sum_comm' ?_
    intro i j
    simp only [mem_erase]
    constructor
    · exact fun a => ⟨⟨a.2.1.symm,a.1⟩,a.2.2⟩
    exact fun a => ⟨a.1.2,a.1.1.symm,a.2⟩
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  change _ ≤ 2 * ∑ i ∈ X, ∑ j ∈ X.erase i, f i j
  rw [two_mul (∑ i ∈ X, ∑ j ∈ X.erase i, f i j),← e] -- rewrite both equal summands below
  conv_rhs => lhs; rw [e]
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := (mem_erase.mp hj).2
  have t := h (lin c X) (c i-c j) (fun u => sum_nonneg (hc u))
  have v : f i j = φ (lin c X-(c i-c j)) := by
    unfold f lin
    rw [sum_erase_eq_sub hi]
    congr 1
    ring
  have w : f j i = φ (lin c X+(c i-c j)) := by
    unfold f lin
    rw [sum_erase_eq_sub hj']
    congr 1
    ring
  rw [v,w]
  exact t

theorem duplicate_row (hs : 1 ≤ s) (sz : X.card = s)
    (h : Mid pos φ) (hc : pos → ∀ i ∈ X, 0 ≤ c i) :
    ((s-1:ℕ):ℝ)*φ (lin c X) ≤
      avg (layer (s-1) X) (fun Y => ∑ j ∈ Y, φ (c j+lin c Y)) := by
  have e : (∑ i ∈ X, ∑ _j ∈ X.erase i, φ (lin c X)) =
      (s:ℝ) * (((s-1:ℕ):ℝ)*φ (lin c X)) := by
    have q (i) (hi : i ∈ X) :
        (∑ _j ∈ X.erase i, φ (lin c X)) = ((s-1:ℕ):ℝ)*φ (lin c X) := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,sz]
    rw [sum_congr rfl q,sum_const,nsmul_eq_mul,sz]
  rw [delete_avg hs sz,le_div_iff₀ (by positivity),mul_comm,← e]
  exact duplicate_sum h hc

theorem duplicate_mean (hs : 1 ≤ s) (ht : s ≤ S.card)
    (h : Mid pos φ) (hc : pos → ∀ i ∈ S, 0 ≤ c i) :
    ((s-1:ℕ):ℝ)*avg (layer s S) (fun X => φ (lin c X)) ≤
      avg (layer (s-1) S) (fun Y => ∑ j ∈ Y, φ (c j+lin c Y)) := by
  rw [← K5M2.avg_faces (Nat.sub_le s 1) ht,← avg_mul_left]
  refine avg_mono fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  exact duplicate_row hs sz h (fun u i hi => hc u i (sub hi))

end Erdos1020.Slice.Traces.Draw
end
end FileDrawSwap

/- Erdos1020General/DrawCompare.lean -/
section FileDrawCompare
/-! A sum on a uniform subset is convexly dominated by the sum of
independent uniform draws. No asymptotic approximation is needed. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s : ℕ} {S : Row n} {c : Fin n → ℝ} {φ : ℝ → ℝ} {pos : Prop}

def independent (S : Row n) (c : Fin n → ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | k+1, f => avg S (fun i => independent S c k (fun x => f (c i+x)))

theorem fresh (hs : 1 ≤ s) (ht : s ≤ S.card) (c : Fin n → ℝ) (φ : ℝ → ℝ) :
    avg (layer (s-1) S) (fun Y => ∑ i ∈ S \ Y, φ (c i+lin c Y)) =
      ((S.card-(s-1):ℕ):ℝ)*avg (layer s S) (fun X => φ (lin c X)) := by
  have e : avg (layer s S) (fun X => φ (lin c X)) =
      avg (layer (s-1) S) (fun Y => avg (S \ Y) (fun j => φ (lin c (insert j Y)))) := by
    rw [← inside_pair hs ht (fun X _ => φ (lin c X))]
    refine avg_congr fun X hx => ?_
    have v := powersetCard_nonempty.mpr (show s-1 ≤ X.card by
      rw [(mem_powersetCard.mp hx).2]; omega)
    rw [avg_const v]
  rw [e,← avg_mul_left]
  refine avg_congr fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  rw [← sz,← card_sdiff_of_subset sub,← K5M2.sum_eq_card_mul_avg]
  refine sum_congr rfl fun i hi => ?_
  simp only [lin,sum_insert (mem_sdiff.mp hi).2]

theorem replace_one (hs : 1 ≤ s) (ht : s ≤ S.card)
    (h : Mid pos φ) (hc : pos → ∀ i ∈ S, 0 ≤ c i) :
    avg (layer s S) (fun X => φ (lin c X)) ≤
      avg S (fun i => avg (layer (s-1) S) (fun Y => φ (c i+lin c Y))) := by
  rw [avg_swap]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by exact_mod_cast (show 0 < S.card by omega))
  have a : ((S.card:ℝ)*avg (layer (s-1) S) (fun Y => avg S (fun i => φ (c i+lin c Y)))) =
      avg (layer (s-1) S) (fun Y => ∑ i ∈ S \ Y, φ (c i+lin c Y)) +
      avg (layer (s-1) S) (fun Y => ∑ i ∈ Y, φ (c i+lin c Y)) := by
    rw [← avg_mul_left,← avg_add]
    refine avg_congr fun Y hy => ?_
    rw [← K5M2.sum_eq_card_mul_avg,sum_sdiff (mem_powersetCard.mp hy).1]
  rw [a,fresh hs ht,Nat.cast_sub (show s-1 ≤ S.card by omega)]
  linarith only [duplicate_mean hs ht h hc]

theorem compare (ht : s ≤ S.card) (h : Mid pos φ) (hc : pos → ∀ i ∈ S, 0 ≤ c i) :
    avg (layer s S) (fun X => φ (lin c X)) ≤ independent S c s φ := by
  induction s generalizing φ with
  | zero => simp [layer,lin,avg,independent]
  | succ k ih =>
    rw [independent]
    refine (replace_one (by omega) ht h hc).trans (avg_mono fun i hi => ?_)
    exact ih (by omega) (h.shift (fun p => hc p i hi))

theorem even_mid (d : ℕ) (hd : d ≤ 4) : Mid False (fun x => x^(2*d)) := by
  intro x t _
  have p := sq_nonneg t
  have q := sq_nonneg (t^2)
  have a := sq_nonneg (t^3)
  have b := sq_nonneg (t^4)
  have g := sq_nonneg (t*x)
  have e := sq_nonneg (t^2*x)
  have f := sq_nonneg (t*x^2)
  have u := sq_nonneg (t^3*x)
  have v := sq_nonneg (t*x^3)
  have w := sq_nonneg (t^2*x^2)
  interval_cases d <;> norm_num <;> linarith only [p,q,a,b,g,e,f,u,v,w]

theorem small_mid (d : ℕ) (hd : d ≤ 4) : Mid True (fun x => x^d) := by
  intro x t h
  have p := sq_nonneg t
  have q := sq_nonneg (t^2)
  have a := sq_nonneg (t*x)
  have u := mul_nonneg (h trivial) p
  interval_cases d <;> norm_num <;> linarith only [p,q,a,u]

theorem centered_compare (ht : s ≤ S.card) (c : Fin n → ℝ) (d : ℕ) (hd : d ≤ 4) :
    avg (layer s S) (fun X => (lin c X)^(2*d)) ≤ independent S c s (fun x => x^(2*d)) :=
  compare ht (even_mid d hd) False.elim

theorem square_compare (ht : s ≤ S.card) (c : Fin n → ℝ) (d : ℕ) (hd : d ≤ 4) :
    avg (layer s S) (fun X => (power c 2 X)^d) ≤
      independent S (fun i => c i^2) s (fun x => x^d) :=
  compare ht (small_mid d hd) (fun _ _ _ => sq_nonneg _)

end Erdos1020.Slice.Traces.Draw
end
end FileDrawCompare

/- Erdos1020General/DrawIndependent.lean -/
section FileDrawIndependent
/-! Distinguish a draw in a product and expand its multiplicity. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s r d : ℕ} {S : Row n} {c : Fin n → ℝ}

theorem independent.add (S : Row n) (c : Fin n → ℝ) (s : ℕ) (f g : ℝ → ℝ) :
    independent S c s (fun x => f x + g x) = independent S c s f + independent S c s g := by
  induction s generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [independent,independent,independent,← avg_add]
    exact avg_congr fun i _ => ih _ _

theorem independent.scale (S : Row n) (c : Fin n → ℝ) (s : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    independent S c s (fun x => a * f x) = a * independent S c s f := by
  induction s generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [independent,independent,← avg_mul_left]
    exact avg_congr fun i _ => ih _

theorem independent.constant (hS : S.Nonempty) (c : Fin n → ℝ) (s : ℕ) (a : ℝ) :
    independent S c s (fun _ => a) = a := by
  induction s with
  | zero => rfl
  | succ k ih => rw [independent]; simp_rw [ih]; exact avg_const hS a

theorem independent.sum {ι : Type*} (S : Row n) (c : Fin n → ℝ)
    (s : ℕ) (A : Finset ι) (f : ι → ℝ → ℝ) :
    independent S c s (fun x => ∑ j ∈ A, f j x) = ∑ j ∈ A, independent S c s (f j) := by
  induction s generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [independent]
    simp_rw [ih (fun j x => f j (_ + x))]
    rw [K5M2.avg_sum_fn S A (fun j i => independent S c k (fun x => f j (c i+x)))]
    rfl

theorem independent.distinguish (S : Row n) (c : Fin n → ℝ) (s : ℕ) (f : ℝ → ℝ) :
    independent S c (s+1) (fun x => x*f x) =
      ((s:ℝ)+1)*avg S (fun i => c i*independent S c s (fun x => f (c i+x))) := by
  induction s generalizing f with
  | zero => simp [independent]
  | succ k ih =>
    let g (i j : Fin n) := c j*independent S c k (fun x => f (c i+(c j+x)))
    have eq (i : Fin n) :
        independent S c (k+1) (fun x => (c i+x)*f (c i+x)) =
          c i*independent S c (k+1) (fun x => f (c i+x)) +
          ((k:ℝ)+1)*avg S (g i) := by
      simp only [add_mul (c i)]
      rw [independent.add,independent.scale,ih (fun x => f (c i+x))]
    have e : avg S (fun i => avg S (g i)) =
        avg S (fun j => c j*independent S c (k+1) (fun x => f (c j+x))) := by
      rw [avg_swap]
      refine avg_congr fun j _ => ?_
      rw [independent,← avg_mul_left]
      exact avg_congr fun i _ => by simp only [g,add_left_comm (c i) (c j)]
    conv_lhs => rw [independent]
    simp_rw [eq]
    rw [avg_add,avg_mul_left,e,Nat.cast_succ]
    ring

def moment (S : Row n) (c : Fin n → ℝ) (s d : ℕ) :=
  independent S c s fun x => x^d

theorem moment.step (S : Row n) (c : Fin n → ℝ) (s d : ℕ) :
    moment S c (s+1) (d+1) = ∑ j ∈ range (d+1),
        (d.choose j : ℝ) * (((s:ℝ)+1)*avg S (fun i => c i^(j+1))) * moment S c s (d-j) := by
  have e (i : Fin n) :
      c i * independent S c s (fun x => (c i+x)^d) =
        ∑ j ∈ range (d+1), (d.choose j : ℝ)* c i^(j+1) * moment S c s (d-j) := by
    have ep (x : ℝ) : (c i+x)^d = ∑ j ∈ range (d+1), (d.choose j : ℝ)*c i^j * x^(d-j) := by
      rw [add_pow]
      exact sum_congr rfl fun j _ => by ring
    simp_rw [ep]
    rw [independent.sum S c s _ (fun j x => (d.choose j : ℝ)*c i^j*x^(d-j)),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [independent.scale,pow_succ,moment]
    ring
  unfold moment
  conv_lhs =>
    arg 4; ext x; rw [pow_succ']
  rw [independent.distinguish S c s (fun x => x^d)]
  simp_rw [e]
  rw [K5M2.avg_sum_fn S _ (fun j i => (d.choose j : ℝ)* c i^(j+1) * moment S c s (d-j)),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [avg_mul_right,avg_mul_left,moment]
  ring

end Erdos1020.Slice.Traces.Draw
end
end FileDrawIndependent

/- Erdos1020General/DrawRecurrence.lean -/
section FileDrawRecurrence
/-! The one-block recurrence for absolute moment bounds. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s r d : ℕ} {S : Row n} {c : Fin n → ℝ}

variable {C W : ℝ} {D : ℕ} {P A : ℕ → ℝ}

structure Recurrence (P A : ℕ → ℝ) (D : ℕ) : Prop where
  start : A 0 = 1
  nonneg : ∀ j ≤ D, 0 ≤ A j
  next : ∀ j < D, ∑ k ∈ range (j+1), (j.choose k:ℝ) * P (k+1) * A (j-k) ≤ A (j+1)

theorem Recurrence.bound (h : Recurrence P A D) (hne : S.Nonempty)
    (hp : ∀ j, |(r:ℝ) * avg S (fun i => c i^(j+1))| ≤ P (j+1))
    (hs : s ≤ r) (hd : d ≤ D) : |moment S c s d| ≤ A d := by
  induction s generalizing d with
  | zero =>
    cases d with
    | zero => simp [moment,independent,h.start]
    | succ d => simpa [moment,independent] using h.nonneg _ hd
  | succ k ih =>
    cases d with
    | zero => simp [moment,h.start,independent.constant hne]
    | succ d =>
      rw [moment.step]
      refine le_trans (abs_sum_le_sum_abs _ _) ((sum_le_sum ?_).trans (h.next _ hd))
      intro j hj
      have u : (k:ℝ)+1 ≤ (r:ℝ) := by exact_mod_cast hs
      have a : |((k:ℝ)+1)*avg S (fun i => c i^(j+1))| ≤ P (j+1) := by
        refine le_trans ?_ (hp j)
        rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1),
          abs_of_nonneg (by positivity : 0 ≤ (r:ℝ))]
        exact mul_le_mul_of_nonneg_right u (abs_nonneg _)
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d.choose j : ℝ))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity)) (ih (by omega) (by omega))
        (abs_nonneg _) (mul_nonneg (by positivity) ((abs_nonneg _).trans a))

theorem abs_average {α : Type*} (S : Finset α) (f : α → ℝ) :
    |avg S f| ≤ avg S (fun i => |f i|) := by
  rw [avg,avg,abs_div,abs_of_nonneg (by positivity : 0 ≤ (S.card:ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem point_power {x : ℝ} (h : |x| ≤ C) (hd : 2 ≤ d) :
    |x^d| ≤ x^2 * C^(d-2) := by
  have a : |x|^d = |x|^2 * |x|^(d-2) := by rw [← pow_add,Nat.add_sub_of_le hd]
  rw [abs_pow,a,sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (sq_nonneg _)

theorem population_power (hc : ∀ i ∈ S, |c i| ≤ C) (hC : 0 ≤ C)
    (hw : (r:ℝ)*avg S (fun i => c i^2) ≤ W) (hd : 2 ≤ d) :
    |(r:ℝ) * avg S (fun i => c i^d)| ≤ W * C^(d-2) := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ))]
  have e : |avg S (fun i => c i^d)| ≤ avg S (fun i => c i^2 * C^(d-2)) :=
    (abs_average _ _).trans (avg_mono fun i hi => point_power (hc i hi) hd)
  rw [avg_mul_right] at e
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (r:ℝ))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (by positivity)

def first (C W : ℝ) (j : ℕ) := if j = 1 then 0 else W*C^(j-2)
def second (C W : ℝ) (j : ℕ) := W*C^(2*j-2)

structure Population (S : Row n) (c : Fin n → ℝ) (r : ℕ) (C W : ℝ) : Prop where
  nonempty : S.Nonempty
  radius : 0 ≤ C
  cap : ∀ i ∈ S, |c i| ≤ C
  center : avg S c = 0
  energy : (r:ℝ)*avg S (fun i => c i^2) ≤ W

theorem Population.one (h : Population S c r C W) (j : ℕ) :
    |(r:ℝ)*avg S (fun i => c i^(j+1))| ≤ first C W (j+1) := by
  cases j with
  | zero => simp [first,h.center]
  | succ j =>
    simp only [first,Nat.succ.injEq, Nat.succ_ne_zero, ↓reduceIte]
    exact population_power h.cap h.radius h.energy (by omega)

theorem Population.two (h : Population S c r C W) (j : ℕ) :
    |(r:ℝ)*avg S (fun i => (c i^2)^(j+1))| ≤ second C W (j+1) := by
  simp only [← pow_mul,second]
  exact population_power h.cap h.radius h.energy (by omega)

theorem Population.lin_even (h : Population S c r C W) (a : Recurrence (first C W) A 8)
    (hs : s ≤ r) (ht : s ≤ S.card) (hd : d ≤ 4) :
    avg (layer s S) (fun X => (lin c X)^(2*d)) ≤ A (2*d) :=
  (centered_compare ht c d hd).trans
    ((le_abs_self _).trans (a.bound h.nonempty h.one hs (by omega)))

theorem Population.power_two (h : Population S c r C W) (a : Recurrence (second C W) A 4)
    (hs : s ≤ r) (ht : s ≤ S.card) (hd : d ≤ 4) :
    avg (layer s S) (fun X => (power c 2 X)^d) ≤ A d :=
  (square_compare ht c d hd).trans
    ((le_abs_self _).trans (a.bound h.nonempty h.two hs hd))

end Erdos1020.Slice.Traces.Draw
end
end FileDrawRecurrence

/- Erdos1020General/DrawYoung.lean -/
section FileDrawYoung
/-! From two marginal power bounds to an arbitrary product of local powers. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s r d : ℕ} {S : Row n} {c : Fin n → ℝ}

variable {x y : ℝ} {a b : ℕ}

theorem tangent (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℕ) :
    ((a:ℝ)+1)*y^a*(x-y) ≤ x^(a+1)-y^(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ]
    have h := mul_nonneg (show (0:ℝ) ≤ ((a:ℝ)+1)*y^a by positivity) (sq_nonneg (x-y))
    simp only [pow_succ] at *
    linarith only [mul_le_mul_of_nonneg_left ih hx, h]

theorem weighted (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℕ) :
    ((a:ℝ)+b) * (x^a*y^b) ≤ (a:ℝ)*x^(a+b) + (b:ℝ)*y^(a+b) := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      have u := mul_le_mul_of_nonneg_left (tangent hx hy b)
        (show 0 ≤ ((a:ℝ)+1)*x^(a+1) by positivity)
      have v := mul_le_mul_of_nonneg_left (tangent hy hx a)
        (show 0 ≤ ((b:ℝ)+1)*y^(b+1) by positivity)
      have w := mul_nonneg (show 0 ≤ ((a:ℝ)+1)*((b:ℝ)+1)*x^a*y^b by positivity) (sq_nonneg (x-y))
      rw [pow_add x (a+1) (b+1),pow_add y (a+1) (b+1),Nat.cast_succ,Nat.cast_succ]
      simp only [pow_succ] at *
      linarith only [u,v,w]

def size (c : Fin n → ℝ) (X : Row n) := Real.sqrt (power c 2 X)
theorem size_nn (c : Fin n → ℝ) (X : Row n) : 0 ≤ size c X := Real.sqrt_nonneg _
theorem size_sq (c : Fin n → ℝ) (X : Row n) :
    size c X ^ 2 = power c 2 X := Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))

theorem local_power (c : Fin n → ℝ) (X : Row n) (hd : 2 ≤ d) :
    |power c d X| ≤ size c X ^ d := by
  have t (i) (hi : i ∈ X) : |c i| ≤ size c X := by
    have le : |c i|^2 ≤ size c X ^ 2 := by
      rw [sq_abs,size_sq]
      exact single_le_sum (f := fun j => c j^2) (fun j _ => sq_nonneg _) hi
    exact le_of_sq_le_sq le (size_nn _ _)
  have e : (∑ i ∈ X, c i^2 * size c X ^ (d-2)) = size c X ^ d := by
    rw [← sum_mul,← show size c X ^ 2 = ∑ i ∈ X, c i^2 from size_sq _ _,
      ← pow_add,Nat.add_sub_of_le hd]
  rw [← e]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => point_power (t i hi) hd)

open Sampling

theorem split_local (p : List ℕ) (hp : ∀ j ∈ p, 1 ≤ j) :
    ∃ a b : ℕ, a+b = p.sum ∧ ∀ (c : Fin n → ℝ) (X : Row n),
        |monomial c p X| ≤ |lin c X|^a * size c X ^ b := by
  induction p with
  | nil => exact ⟨0,0,rfl,fun _ _ => by simp [monomial]⟩
  | cons j p ih =>
    obtain ⟨a,b,e,h⟩ := ih (fun i hi => hp _ (List.mem_cons_of_mem _ hi))
    have hj := hp _ (List.mem_cons_self (a := j) (l := p))
    have f (c : Fin n → ℝ) (X : Row n) :
        |monomial c (j::p) X| = |power c j X| * |monomial c p X| := by
      simp only [monomial,List.map_cons,List.prod_cons,abs_mul]
    rcases hj.eq_or_lt with ht | ht
    · subst j
      refine ⟨a+1,b,by simp only [List.sum_cons]; omega,fun c X => ?_⟩
      rw [f,pow_succ',mul_assoc,show power c 1 X = lin c X by simp [power,lin]]
      exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)
    refine ⟨a,j+b,by simp only [List.sum_cons]; omega,fun c X => ?_⟩
    rw [f,pow_add,mul_left_comm _ (size c X ^ j)]
    exact mul_le_mul (local_power c X ht) (h _ _) (abs_nonneg _) (pow_nonneg (size_nn _ _) _)

end Erdos1020.Slice.Traces.Draw
end
end FileDrawYoung

/- Erdos1020General/DrawTable.lean -/
section FileDrawTable
/-! Even majorants, adjacent odd orders and arbitrary monomials through degree eight. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Draw
variable {n s r d : ℕ} {S : Row n} {c : Fin n → ℝ}

variable {C W : ℝ} {M : ℕ → ℝ} {α : Type*}

theorem cauchy (T : Finset α) (f g : α → ℝ) :
    (avg T (fun i => f i*g i))^2 ≤ avg T (fun i => f i^2)*avg T (fun i => g i^2) := by
  simp only [avg,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq T f g) (sq_nonneg _)

theorem nonneg_average (T : Finset α) {f : α → ℝ} (hf : ∀ i ∈ T, 0 ≤ f i) :
    0 ≤ avg T f := div_nonneg (sum_nonneg hf) (by positivity)

structure Table (C W : ℝ) (M : ℕ → ℝ) where
  A : ℕ → ℝ
  B : ℕ → ℝ
  first_rows : Recurrence (first C W) A 8
  second_rows : Recurrence (second C W) B 4
  nn : ∀ j ≤ 8, 0 ≤ M j
  even : ∀ j ≤ 4, A (2*j) ≤ M (2*j) ∧ B j ≤ M (2*j)
  odd : ∀ j < 4, M (2*j) * M (2*(j+1)) ≤ M (2*j+1)^2

theorem Table.interpolate (h : Table C W M) (T : Finset α) (f : α → ℝ)
    (even : ∀ j ≤ 4, avg T (fun i => (f i)^(2*j)) ≤ M (2*j))
    (hd : d ≤ 8) : avg T (fun i => (f i)^d) ≤ M d := by
  let j := d/2
  have t : j ≤ 4 := by unfold j; omega
  by_cases e : d = 2*j
  · rw [e]; exact even j t
  have u : d = 2*j+1 := by unfold j at *; omega
  have v : j < 4 := by omega
  have k := cauchy T (fun i => (f i)^j) (fun i => (f i)^(j+1))
  have a (i) (l : ℕ) : ((f i)^l)^2 = (f i)^(2*l) := by rw [← pow_mul,mul_comm]
  have b (i) : (f i)^j*(f i)^(j+1) = (f i)^d := by rw [← pow_add]; congr 1; omega
  simp only [a,b] at k
  have z : 0 ≤ avg T (fun i => (f i)^(2*(j+1))) :=
    nonneg_average _ fun i _ => by rw [← a]; exact sq_nonneg _
  apply le_of_sq_le_sq _ (h.nn d hd)
  refine k.trans ((mul_le_mul (even j t) (even (j+1) v) z (h.nn _ (by omega))).trans ?_)
  rw [u]
  exact h.odd _ v

theorem Table.lin_bound (h : Table C W M) (p : Population S c r C W)
    (hs : s ≤ r) (ht : s ≤ S.card) (hd : d ≤ 8) :
    avg (layer s S) (fun X => |lin c X|^d) ≤ M d := by
  refine h.interpolate _ (fun X => |lin c X|) (fun j hj => ?_) hd
  simp only [pow_mul,sq_abs]
  have a := (p.lin_even h.first_rows hs ht hj).trans (h.even j hj).1
  simpa only [pow_mul] using a

theorem Table.size_bound (h : Table C W M) (p : Population S c r C W)
    (hs : s ≤ r) (ht : s ≤ S.card) (hd : d ≤ 8) :
    avg (layer s S) (fun X => size c X^d) ≤ M d := by
  refine h.interpolate _ (size c) (fun j hj => ?_) hd
  simp only [pow_mul,size_sq]
  exact (p.power_two h.second_rows hs ht hj).trans (h.even j hj).2

open Sampling

theorem Table.local_bound (h : Table C W M) (p : Population S c r C W)
    (hs : s ≤ r) (ht : s ≤ S.card) (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j) (hd : l.sum ≤ 8) :
    avg (layer s S) (fun X => |monomial c l X|) ≤ M l.sum := by
  obtain ⟨a,b,e,t⟩ := split_local (n := n) l hl
  refine (avg_mono (A := layer s S) fun X _ => t c X).trans ?_
  rw [← e] at hd ⊢
  by_cases z : a+b = 0
  · have u : a = 0 := by omega
    have v : b = 0 := by omega
    simpa [u,v] using h.lin_bound p hs ht hd
  have q : 0 < (a:ℝ)+b := by exact_mod_cast (show 0 < a+b by omega)
  apply le_of_mul_le_mul_left _ q
  rw [← avg_mul_left,add_mul]
  refine (avg_mono fun X _ => weighted (abs_nonneg (lin c X)) (size_nn c X) a b).trans ?_
  rw [avg_add,avg_mul_left,avg_mul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.lin_bound p hs ht hd) (by positivity))
    (mul_le_mul_of_nonneg_left (h.size_bound p hs ht hd) (by positivity))

theorem Table.local_square (h : Table C W M) (p : Population S c r C W)
    (hs : s ≤ r) (ht : s ≤ S.card) (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j) (hd : l.sum ≤ 4) :
    avg (layer s S) (fun X => monomial c l X^2) ≤ M (2*l.sum) := by
  have t := h.local_bound p hs ht (l++l)
    (by simpa only [List.mem_append,or_self] using hl)
    (by rw [List.sum_append]; omega)
  have e (X : Row n) : |monomial c (l++l) X| = monomial c l X^2 := by
    simp only [monomial,List.map_append,List.prod_append,← sq]
    exact abs_of_nonneg (sq_nonneg _)
  simpa only [e,List.sum_append,two_mul] using t

end Erdos1020.Slice.Traces.Draw
end
end FileDrawTable
