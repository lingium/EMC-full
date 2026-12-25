module

public import Vendor.Erdos1020General.Group03ChordProjection

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/CertGram.lean -/
section FileCertGram
/-! The sign of a Gram multiplier. The reader stores the lower
triangle once, and doubles the off-diagonal entries before summing. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {ι J B E : Type*} [Fintype ι] [Fintype J] [Fintype B] [Fintype E]

def gram (R : ι → J → ℝ) (i j : ι) := ∑ t, R i t * R j t

def pairing (R : ι → J → ℝ) (M : ι → ι → ℝ) :=
  ∑ i, ∑ j, gram R i j * M i j

omit [Fintype ι] in
theorem gram_symm (R : ι → J → ℝ) (i j : ι) : gram R i j = gram R j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem pairing_eq (R : ι → J → ℝ) (M : ι → ι → ℝ) :
    pairing R M = ∑ t, form (fun i => R i t) (fun i => R i t) M := by
  unfold pairing gram form
  simp only [sum_mul, mul_sum, mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pairing_nonneg (R : ι → J → ℝ) {M : ι → ι → ℝ} (p : Positive M) :
    0 ≤ pairing R M := by
  rw [pairing_eq]
  exact sum_nonneg fun _ _ => p _

variable [LinearOrder ι]

def triangular (R : ι → J → ℝ) (i j : ι) :=
  if j < i then 2 * gram R i j else if j = i then gram R i j else 0

def lowerSum (W M : ι → ι → ℝ) :=
  ∑ i, ∑ j ∈ univ.filter (· ≤ i), W i j * M i j

theorem lower_full (R : ι → J → ℝ) (M : ι → ι → ℝ) :
    lowerSum (triangular R) M = ∑ i, ∑ j, triangular R i j * M i j := by
  refine sum_congr rfl fun i _ => sum_subset (filter_subset _ _) fun j _ h => ?_
  have lt : i < j := lt_of_not_ge (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩))
  simp [triangular,lt.not_gt,lt.ne']

omit [Fintype ι] in
theorem triangular_sum (R : ι → J → ℝ) (i j : ι) :
    triangular R i j + triangular R j i = 2 * gram R i j := by
  rcases lt_trichotomy i j with lt | rfl | lt
  · simp [triangular,lt,lt.not_gt,lt.ne',gram_symm R j i]
  · simp [triangular,two_mul]
  simp [triangular,lt,lt.not_gt,lt.ne']

theorem triangle_eq (R : ι → J → ℝ) (M : ι → ι → ℝ) (s : ∀ i j, M i j = M j i) :
    lowerSum (triangular R) M = pairing R M := by
  rw [lower_full]
  have e : (∑ i, ∑ j, triangular R i j * M i j) =
      ∑ i, ∑ j, triangular R j i * M i j := by
    conv_lhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (_ * ·) (s j i)
  apply (mul_right_inj' (show (2:ℝ) ≠ 0 by norm_num)).mp
  rw [two_mul]
  conv_lhs => rhs; rw [e]
  unfold pairing
  simp only [← sum_add_distrib, mul_sum, ← add_mul, triangular_sum, mul_assoc]

theorem block_nonneg (R : ι → J → ℝ) {M : ι → ι → ℝ}
    (p : Positive M) (s : ∀ i j, M i j = M j i) : 0 ≤ lowerSum (triangular R) M := by
  rw [triangle_eq R M s]
  exact pairing_nonneg R p

structure Block where
  rows : ℕ
  cols : ℕ
  M : Fin rows → Fin rows → ℝ
  R : Fin rows → Fin cols → ℝ
  symm : ∀ i j, M i j = M j i
  psd : Positive M

def Block.value (b : Block) := lowerSum (triangular b.R) b.M

theorem sos_nonneg (b : B → Block) (q w : E → ℝ) (eq : ∀ e, q e = 0) :
    0 ≤ (∑ j, (b j).value) + ∑ e, w e * q e := by
  simp only [eq,mul_zero,sum_const_zero,add_zero]
  exact sum_nonneg fun j _ => block_nonneg (b j).R (b j).psd (b j).symm

end Erdos1020.Slice.Certificate
end
end FileCertGram

/- Erdos1020General/CertEnvelope.lean -/
section FileCertEnvelope
/-! A polynomial evaluated on a box only needs a list of basis values
in [-1,1]. We separate the constant coefficient for the signed bound. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {T : Type*} [Fintype T]

structure Coeff (T : Type*) where
  center : ℝ
  tail : T → ℝ

namespace Coeff
def zero (T : Type*) : Coeff T := ⟨0,fun _ => 0⟩

def val (p : Coeff T) (x : T → ℝ) := p.center + ∑ t, p.tail t * x t
def rad (p : Coeff T) := ∑ t, |p.tail t|
def norm (p : Coeff T) := |p.center| + p.rad
def top (p : Coeff T) := p.center + p.rad
def mix (p q : Coeff T) (a : ℝ) :=
  Coeff.mk (p.center + a*q.center) (fun t => p.tail t + a*q.tail t)

variable (p q : Coeff T) {x : T → ℝ}

theorem mix_val (a : ℝ) (x : T → ℝ) :
    (p.mix q a).val x = p.val x + a*q.val x := by
  simp only [mix,val,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

@[simp] theorem zero_val (x : T → ℝ) : (zero T).val x = 0 := by simp [zero,val]

theorem rad_le (hx : ∀ t, |x t| ≤ 1) : |p.val x - p.center| ≤ p.rad := by
  rw [val,add_sub_cancel_left]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun t _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx t)

theorem val_upper (hx : ∀ t, |x t| ≤ 1) : p.val x ≤ p.top := by
  unfold top
  linarith only [(abs_le.mp (p.rad_le hx)).2]

theorem val_abs (hx : ∀ t, |x t| ≤ 1) : |p.val x| ≤ p.norm := by
  have e := abs_add_le p.center (p.val x - p.center)
  rw [add_sub_cancel] at e
  exact e.trans (add_le_add_right (p.rad_le hx) _)

theorem norm_nonneg : 0 ≤ p.norm := add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem scaled_val (hx : ∀ t, |x t| ≤ 1) {z b : ℝ} (hz : |z| ≤ b) :
    p.val x * z ≤ b * p.norm := by
  apply le_trans (le_abs_self _)
  rw [abs_mul,mul_comm b]
  exact mul_le_mul (p.val_abs hx) hz (abs_nonneg _) p.norm_nonneg

theorem divisor (hx : ∀ t, |x t| ≤ 1) {a e : ℝ} (he : |a - p.val x| ≤ e) :
    2 * |p.center| - p.norm - e ≤ |a| := by
  have h := abs_add_le (p.val x - p.center) (a - p.val x)
  rw [sub_add_sub_cancel'] at h
  have h' := abs_add_le (p.center - a) a
  rw [sub_add_cancel,abs_sub_comm p.center a] at h'
  unfold norm
  linarith only [h,h',he,p.rad_le hx]

end Coeff

theorem residual_inverse {a v L e : ℝ} (pos : 0 < L)
    (lo : L ≤ |a|) (h : |1-a*v| ≤ e) : |a⁻¹-v| ≤ e/L := by
  have ne := abs_pos.mp (lt_of_lt_of_le pos lo)
  apply (le_div_iff₀ pos).mpr
  apply le_trans (mul_le_mul_of_nonneg_left lo (abs_nonneg _))
  rwa [← abs_mul, sub_mul, inv_mul_cancel₀ ne, mul_comm v]

theorem product_error {a b p q e f P Q : ℝ} (ha : |a-p| ≤ e) (hb : |b-q| ≤ f)
    (hp : |p| ≤ P) (hq : |q| ≤ Q) :
    |a*b-p*q| ≤ e*(Q+f)+P*f := by
  have hb' : |b| ≤ Q+f := by
    have h := abs_add_le q (b-q)
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add hq hb)
  rw [show a*b-p*q = (a-p)*b + p*(b-q) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul ha hb' (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [abs_mul]
  exact mul_le_mul hp hb (abs_nonneg _) ((abs_nonneg _).trans hp)

end Erdos1020.Slice.Certificate
end
end FileCertEnvelope

/- Erdos1020General/CertResidual.lean -/
section FileCertResidual
/-! Conservative cost of coefficient errors. Even if a variable
will later be replaced by a lower bound, errors at this stage use
the original absolute bound, including in the constant column. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {I J R S T : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype S] [Fintype T]

def value (w : I → ℝ) (A : I → J → ℝ) (z : J → ℝ) :=
  ∑ i, w i * ∑ j, A i j * z j

def cost (w : I → Coeff R) (eps : I → J → ℝ) (B : J → ℝ) :=
  ∑ i, ∑ j, (w i).norm * B j * eps i j

def Collects (w : I → Coeff R) (A : I → J → Coeff S) (p : J → Coeff T)
    (x : R → ℝ) (y : S → ℝ) (t : T → ℝ) :=
  ∀ j, (p j).val t = ∑ i, (w i).val x * (A i j).val y

theorem collect {w : I → Coeff R} {A : I → J → Coeff S} {p : J → Coeff T}
    {x : R → ℝ} {y : S → ℝ} {t : T → ℝ} (h : Collects w A p x y t) (z : J → ℝ) :
    value (fun i => (w i).val x) (fun i j => (A i j).val y) z =
      ∑ j, (p j).val t * z j := by
  unfold value
  unfold Collects at h
  simp only [h, sum_mul, mul_assoc, mul_sum]
  exact sum_comm

theorem scalar_error {w b e z a c u : ℝ} (hw : |w| ≤ u) (hz : |z| ≤ b) (ha : |a-c| ≤ e) :
    w*(a*z) ≤ w*(c*z) + u*b*e := by
  have p := mul_le_mul hw hz (abs_nonneg _) ((abs_nonneg _).trans hw)
  have q := mul_le_mul p ha (abs_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans p)
  rw [← abs_mul,← abs_mul] at q
  linarith only [(abs_le.mp q).2]

theorem residual {w : I → Coeff R} {A : I → J → Coeff S} {p : J → Coeff T}
    {x : R → ℝ} {y : S → ℝ} {t : T → ℝ}
    {a eps : I → J → ℝ} {z B : J → ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hz : ∀ j, |z j| ≤ B j)
    (ha : ∀ i j, |a i j - (A i j).val y| ≤ eps i j) (h : Collects w A p x y t) :
    value (fun i => (w i).val x) a z ≤ (∑ j, (p j).val t * z j) + cost w eps B := by
  rw [← collect h]
  unfold value cost
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => scalar_error ((w i).val_abs hx) (hz j) (ha i j)

variable [DecidableEq J]

def ceiling (c : J) (p : J → Coeff T) (B : J → ℝ) :=
  (p c).top + ∑ j ∈ univ.erase c, B j * (p j).norm

theorem abs_cap {c : J} {z B : J → ℝ} {t : T → ℝ}
    (ht : ∀ i, |t i| ≤ 1) (hc : z c = 1) (hz : ∀ j, |z j| ≤ B j) (p : J → Coeff T) :
    (∑ j, (p j).val t * z j) ≤ ceiling c p B := by
  rw [← add_sum_erase _ _ (mem_univ c),hc,mul_one]
  exact add_le_add ((p c).val_upper ht) (sum_le_sum fun j _ => (p j).scaled_val ht (hz j))

def shift (c v : J) (p : J → Coeff T) (l : ℝ) (j : J) :=
  if j = c then (p c).mix (p v) l else if j = v then Coeff.zero T else p j

theorem shifted_value {c v : J} {z : J → ℝ} {t : T → ℝ} {l : ℝ}
    (ne : v ≠ c) (hc : z c = 1) (p : J → Coeff T) :
    (∑ j, (shift c v p l j).val t * z j) =
      (∑ j, (p j).val t * z j) + (p v).val t * (l - z v) := by
  have mem : v ∈ (univ : Finset J).erase c := mem_erase.mpr ⟨ne,mem_univ _⟩
  have rest :
      (∑ j ∈ (univ.erase c).erase v, (shift c v p l j).val t * z j) =
      ∑ j ∈ (univ.erase c).erase v, (p j).val t * z j := by
    refine sum_congr rfl fun j hj => ?_
    have e := mem_erase.mp hj
    simp [shift,e.1,(mem_erase.mp e.2).1]
  rw [← add_sum_erase _ _ (mem_univ c),← add_sum_erase _ (fun j => (p j).val t * z j)
    (mem_univ c),← add_sum_erase _ _ mem,
    ← add_sum_erase _ (fun j => (p j).val t * z j) mem,rest]
  simp only [shift,ne,↓reduceIte,Coeff.mix_val,Coeff.zero_val,hc]
  ring

theorem shifted_cap {c v : J} {z B : J → ℝ} {t : T → ℝ} {l : ℝ} {p : J → Coeff T}
    (ne : v ≠ c) (ht : ∀ i, |t i| ≤ 1) (hc : z c = 1) (hz : ∀ j, |z j| ≤ B j)
    (hl : l ≤ z v) (neg : (p v).top ≤ 0) :
    (∑ j, (p j).val t * z j) ≤ ceiling c (shift c v p l) B := by
  apply le_trans _ (abs_cap ht hc hz _)
  rw [shifted_value ne hc]
  exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
    (((p v).val_upper ht).trans neg) (sub_nonpos.mpr hl))

end Erdos1020.Slice.Certificate
end
end FileCertResidual

/- Erdos1020General/CertConvolution.lean -/
section FileCertConvolution
/-! Exact collection of columns by convolution, without hypotheses
on the degree of the scalar functions. The zeroth entry is indexed
by none, whose basis value is one. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {I J R S T : Type*} [Fintype I] [Fintype R] [Fintype S] [Fintype T]

def basis (x : R → ℝ) : Option R → ℝ
  | none => 1
  | some i => x i

def Coeff.entry (p : Coeff R) : Option R → ℝ
  | none => p.center
  | some i => p.tail i

def array (p : Option R → ℝ) : Coeff R := ⟨p none,fun i => p (some i)⟩

theorem array_val (p : Option R → ℝ) (x : R → ℝ) :
    (array p).val x = ∑ r, p r * basis x r := by
  rw [Fintype.sum_option]
  simp only [basis,mul_one,array,Coeff.val]

theorem entry_val (p : Coeff R) (x : R → ℝ) :
    p.val x = ∑ r, p.entry r * basis x r := array_val p.entry x

variable [DecidableEq T]

def conv (add : Option R → Option S → Option T) (p : Coeff R) (q : Coeff S) :=
  array (fun t => ∑ r, ∑ s, if add r s = t then p.entry r * q.entry s else 0)

def compatible (add : Option R → Option S → Option T)
    (x : R → ℝ) (y : S → ℝ) (t : T → ℝ) :=
  ∀ r s, basis t (add r s) = basis x r * basis y s

omit [DecidableEq T] in
theorem triple_swap (f : R → S → T → ℝ) :
    (∑ t, ∑ r, ∑ s, f r s t) = ∑ r, ∑ s, ∑ t, f r s t := by
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem conv_val {add : Option R → Option S → Option T} {x : R → ℝ} {y : S → ℝ} {t : T → ℝ}
    (h : compatible add x y t) (p : Coeff R) (q : Coeff S) :
    (conv add p q).val t = p.val x * q.val y := by
  rw [conv,array_val,entry_val p,entry_val q,sum_mul]
  simp only [sum_mul]
  rw [triple_swap (fun r s v => (if add r s = v then p.entry r * q.entry s else 0) * basis t v)]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (add r s)]
  · rw [ite_eq_left rfl,h r s]; ring
  · intro j _ ne
    rw [ite_eq_right ne.symm,zero_mul]
  simp

def total (q : I → Coeff T) := array fun t => ∑ i, (q i).entry t

omit [DecidableEq T] in
theorem total_val (q : I → Coeff T) (t : T → ℝ) :
    (total q).val t = ∑ i, (q i).val t := by
  rw [total,array_val]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (entry_val (q i) t).symm

def columns (add : Option R → Option S → Option T) (w : I → Coeff R) (A : I → J → Coeff S)
    (j : J) := total fun i => conv add (w i) (A i j)

theorem collected {add : Option R → Option S → Option T} {x : R → ℝ} {y : S → ℝ} {t : T → ℝ}
    (h : compatible add x y t) (w : I → Coeff R) (A : I → J → Coeff S) :
    Collects w A (columns add w A) x y t := by
  intro j
  rw [columns,total_val]
  exact sum_congr rfl fun _ _ => conv_val h _ _

end Erdos1020.Slice.Certificate
end
end FileCertConvolution

/- Erdos1020General/CertConclusion.lean -/
section FileCertConclusion
/-! The certificate test in the finite matching argument. All hypotheses
are pointwise, so a single strictly signed coefficient bound works
simultaneously at every parameter in its certified domain. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {I J R S T : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype S] [Fintype T]
  [DecidableEq T] [DecidableEq J]

def accepted (c v : J) (l : ℝ) (B : J → ℝ)
    (w : I → Coeff R) (A : I → J → Coeff S) (eps : I → J → ℝ)
    (add : Option R → Option S → Option T) : Prop :=
  let p := columns add w A
  let chosen := if (p v).top < 0 then shift c v p l else p
  ceiling c chosen B + cost w eps B < 0

def Decomposed (value : ℝ) : Prop :=
  ∃ (m e : ℕ) (b : Fin m → Block) (q w : Fin e → ℝ),
    (∀ i, q i = 0) ∧ value = (∑ j, (b j).value) + ∑ i, w i * q i

theorem Decomposed.nonneg {v : ℝ} (h : Decomposed v) : 0 ≤ v := by
  obtain ⟨_,_,b,q,w,eq,rfl⟩ := h
  exact sos_nonneg b q w eq

theorem sound {c v : J} {l : ℝ} {w : I → Coeff R} {A : I → J → Coeff S}
    {a eps : I → J → ℝ} {z B : J → ℝ} {add : Option R → Option S → Option T}
    {x : R → ℝ} {y : S → ℝ} {t : T → ℝ}
    (ne : v ≠ c) (hc : z c = 1) (hl : l ≤ z v) (hz : ∀ j, |z j| ≤ B j)
    (hx : ∀ i, |x i| ≤ 1) (ht : ∀ i, |t i| ≤ 1) (hm : compatible add x y t)
    (ha : ∀ i j, |a i j - (A i j).val y| ≤ eps i j)
    (test : accepted c v l B w A eps add) :
    ¬ Decomposed (value (fun i => (w i).val x) a z) := by
  intro valid
  have lower := valid.nonneg.trans (residual hx hz ha (collected hm w A))
  unfold accepted at test
  dsimp only at test
  split at test
  · next negative =>
    exact test.not_ge (lower.trans (add_le_add_left (shifted_cap ne ht hc hz hl negative.le) _))
  exact test.not_ge (lower.trans (add_le_add_left (abs_cap ht hc hz _) _))

/-- If every possible realization gives a Gram decomposition of the
linear combination, the strict test excludes any such realization. -/
theorem exclude {Ω : Type*} {c v : J} {l : ℝ} {w : I → Coeff R}
    {A : I → J → Coeff S} {eps : I → J → ℝ} {B : J → ℝ}
    {add : Option R → Option S → Option T} {z : Ω → J → ℝ}
    {x : Ω → R → ℝ} {y : Ω → S → ℝ} {t : Ω → T → ℝ} {a : Ω → I → J → ℝ}
    (ne : v ≠ c) (hc : ∀ o, z o c = 1) (hl : ∀ o, l ≤ z o v)
    (hz : ∀ o j, |z o j| ≤ B j) (hx : ∀ o i, |x o i| ≤ 1)
    (ht : ∀ o i, |t o i| ≤ 1) (hm : ∀ o, compatible add (x o) (y o) (t o))
    (ha : ∀ o i j, |a o i j - (A i j).val (y o)| ≤ eps i j)
    (pos : ∀ o, Decomposed (value (fun i => (w i).val (x o)) (a o) (z o)))
    (test : accepted c v l B w A eps add) : IsEmpty Ω :=
  ⟨fun o => sound ne (hc o) (hl o) (hz o) (hx o) (ht o) (hm o) (ha o) test (pos o)⟩

end Erdos1020.Slice.Certificate
end
end FileCertConclusion

/- Erdos1020General/CertOrder.lean -/
section FileCertOrder
/-! Identifying each stored triangular row with its term in a Gram sum. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

def tri (d : ℕ) := d*(d+1)/2

def position (i j : ℕ) := tri (max i j) + min i j

def matrix (f : ℕ → ℝ) (o d : ℕ) (i j : Fin d) : ℝ :=
  f (o + position i.val j.val)

theorem matrix.symm (f : ℕ → ℝ) (o d : ℕ) (i j : Fin d) :
    matrix f o d i j = matrix f o d j i := by
  simp only [matrix,position,max_comm i.val, min_comm i.val]

theorem matrix.lower (f : ℕ → ℝ) (o d : ℕ) (i j : Fin d) (h : j ≤ i) :
    matrix f o d i j = f (o + (tri i.val + j.val)) := by
  have g : j.val ≤ i.val := h
  simp only [matrix,position,max_eq_left g,min_eq_right g]

theorem tri_step (d : ℕ) : tri (d+1) = tri d+(d+1) := by
  unfold tri
  rw [show (d+1)*(d+1+1)=d*(d+1)+2*(d+1) by ring]
  omega

theorem tri_sum (d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (tri d), f i =
      ∑ i ∈ range d, ∑ j ∈ range (i+1), f (tri i+j) := by
  induction d with
  | zero => simp [tri]
  | succ d ih =>
    rw [tri_step,sum_range_add,ih]
    conv_rhs => rw [sum_range_succ]

theorem tri_fin (d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (tri d), f i =
      ∑ i : Fin d, ∑ j ∈ univ.filter (· ≤ i), f (tri i.val + j.val) := by
  rw [tri_sum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => Eq.symm ?_
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hj).2)
  · intro x _ y _ h
    exact Fin.ext h
  · intro j hj
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    exact ⟨⟨j,lt_of_le_of_lt le i.isLt⟩,mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩
  exact fun _ _ => rfl

def Represents (w : ℕ → ℝ) (o d : ℕ) (R : Fin d → Fin d → ℝ) :=
  ∀ i j : Fin d, j ≤ i → matrix w o d i j = triangular R i j

theorem sum_block {w : ℕ → ℝ} {o d : ℕ} {R : Fin d → Fin d → ℝ}
    (h : Represents w o d R) (f : ℕ → ℝ) :
    ∑ i ∈ range (tri d), w (o+i) * f (o+i) = lowerSum (triangular R) (matrix f o d) := by
  rw [tri_fin]
  unfold lowerSum
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have l := (mem_filter.mp hj).2
  rw [← h i j l,matrix.lower _ _ _ _ _ l,matrix.lower _ _ _ _ _ l]

def extent : List ℕ → ℕ
  | [] => 0
  | d :: ds => tri d + extent ds

def Valid (f : ℕ → ℝ) (o : ℕ) : List ℕ → Prop
  | [] => True
  | d :: ds => Positive (matrix f o d) ∧ Valid f (o+tri d) ds

def Factored (w : ℕ → ℝ) (o : ℕ) : List ℕ → Prop
  | [] => True
  | d :: ds => (∃ R, Represents w o d R) ∧ Factored w (o+tri d) ds

theorem blocks_sum {w f : ℕ → ℝ} {o : ℕ} {ds : List ℕ} (a : Valid f o ds)
    (b : Factored w o ds) :
    ∃ B : Fin ds.length → Block,
      ∑ i ∈ range (extent ds), w (o+i)*f (o+i) = ∑ j, (B j).value := by
  induction ds generalizing o with
  | nil => exact ⟨fun i => Fin.elim0 i,by simp [extent]⟩
  | cons d ds ih =>
    rw [Valid] at a
    rw [Factored] at b
    obtain ⟨R,hR⟩ := b.1
    obtain ⟨B,hB⟩ := ih a.2 b.2
    let x : Block := ⟨d,d,matrix f o d,R,matrix.symm f o d,a.1⟩
    refine ⟨Fin.cons x B,?_⟩
    rw [extent,sum_range_add,sum_block hR]
    simp only [List.length_cons,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc,hB]
    rfl

end Erdos1020.Slice.Certificate
end
end FileCertOrder

/- Erdos1020General/CertScores.lean -/
section FileCertScores
/-! A prefix of equalities followed by a list of triangular matrix blocks. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {n e : ℕ} {ds : List ℕ} {J : Type*} [Fintype J]

def readAt (v : Fin n → ℝ) (i : ℕ) := if h : i < n then v ⟨i,h⟩ else 0

theorem readAt.fin (v : Fin n → ℝ) (i : Fin n) : readAt v i.val = v i := by
  simp [readAt,i.isLt]

def Feasible (e : ℕ) (ds : List ℕ) (v : Fin n → ℝ) :=
  (∀ i : Fin e, readAt v i.val = 0) ∧ Valid (readAt v) e ds

def scores (a : Fin n → J → ℝ) (z : J → ℝ) (i : Fin n) := ∑ j, a i j * z j

theorem score_eq (w : Fin n → ℝ) (a : Fin n → J → ℝ) (z : J → ℝ) :
    value w a z = ∑ i ∈ range n, readAt w i * readAt (scores a z) i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [readAt.fin]
  rfl

theorem factor_value {w : Fin n → ℝ} {a : Fin n → J → ℝ} {z : J → ℝ}
    (size : n = e + extent ds) (h : Feasible e ds (scores a z))
    (p : Factored (readAt w) e ds) : Decomposed (value w a z) := by
  obtain ⟨B,hB⟩ := blocks_sum h.2 p
  refine ⟨ds.length,e,B,fun i => readAt (scores a z) i.val,
    fun i => readAt w i.val,h.1,?_⟩
  rw [score_eq]
  conv_lhs => arg 1; rw [size]
  rw [sum_range_add,hB,add_comm]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => readAt w i * readAt (scores a z) i) e).symm

theorem valid_append {f : ℕ → ℝ} {o : ℕ} {xs ys : List ℕ} :
    Valid f o (xs++ys) ↔ Valid f o xs ∧ Valid f (o+extent xs) ys := by
  induction xs generalizing o with
  | nil => simp [Valid,extent]
  | cons d xs ih => simp only [List.cons_append,Valid,ih,extent,add_assoc,and_assoc]

theorem factored_append {w : ℕ → ℝ} {o : ℕ} {xs ys : List ℕ} :
    Factored w o (xs++ys) ↔ Factored w o xs ∧ Factored w (o+extent xs) ys := by
  induction xs generalizing o with
  | nil => simp [Factored,extent]
  | cons d xs ih => simp only [List.cons_append,Factored,ih,extent,add_assoc,and_assoc]

theorem scalar_valid {f : ℕ → ℝ} {o : ℕ} :
    Valid f o (List.replicate n 1) ↔ ∀ i < n, 0 ≤ f (o+i) := by
  induction n generalizing o with
  | zero => simp [Valid]
  | succ n ih =>
    rw [List.replicate_succ,Valid,ih]
    have eq : Positive (matrix f o 1) ↔ 0 ≤ f o := by
      constructor
      · intro h
        simpa [form,matrix,position,tri] using h (fun _ => 1)
      intro h v
      simpa [form,matrix,position,tri,sq,mul_assoc] using mul_nonneg (sq_nonneg (v 0)) h
    rw [eq,show tri 1=1 by decide]
    constructor
    · rintro ⟨a,b⟩ (_|i) hi
      · exact a
      simpa only [add_assoc,add_comm 1 i] using b i (Nat.lt_of_succ_lt_succ hi)
    intro h
    refine ⟨h 0 (Nat.succ_pos _),fun i hi => ?_⟩
    simpa only [add_assoc,add_comm 1 i] using h (i+1) (Nat.succ_lt_succ hi)


end Erdos1020.Slice.Certificate
end
end FileCertScores
