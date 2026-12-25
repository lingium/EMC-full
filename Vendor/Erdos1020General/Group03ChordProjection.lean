module

public import Vendor.Erdos1020General.Group02SliceStars
public import Vendor.EMC.SpectralProj

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/ChordProjection.lean -/
section FileChordProjection
/-! Remove the constant and linear projections from the centred disjoint
average. We use the counting and projection lemmas of EMC.MomentsProj and
EMC.SpectralProj, without a restriction to a critical population. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {α : Type*} [DecidableEq α] [Fintype α] {r : ℕ}

abbrev space (r : ℕ) (α : Type*) [Fintype α] := layer r (univ : Finset α)

def mean (r : ℕ) (f : Finset α → ℝ) : ℝ := avg (space r α) f
def linPart (r : ℕ) (f : Finset α → ℝ) := lin (coeff r f)
def rest (r : ℕ) (f : Finset α → ℝ) (X : Finset α) :=
  f X - mean r f - linPart r f X

def D (r : ℕ) (f : Finset α → ℝ) (X : Finset α) :=
  (mean r f - K r univ f X) / ratio r (Fintype.card α-r) 1

def ip (r : ℕ) (f g : Finset α → ℝ) : ℝ := dot (space r α) f g
def cov (r : ℕ) (f g : Finset α → ℝ) := ip r f g - mean r f * mean r g
def linearGram (r : ℕ) (f g : Finset α → ℝ) := ip r (linPart r f) (linPart r g)

def Projected (r : ℕ) (f : Finset α → ℝ) : Prop :=
  let n := Fintype.card α-r
  let l := linearGram r f f
  Band (lo r n) (hi r n) (cov r f f - l) (ip r (D r f) f - l) (ip r (D r f) (D r f) - l)

theorem van_rest (hr : 0 < r) (hn : r < Fintype.card α) (f : Finset α → ℝ) :
    Van univ r 2 (rest r f) := by
  have he : (space r α).Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  intro B _ hc
  by_cases h : B.card = 0
  · rw [card_eq_zero.mp h]
    simp only [dot, inc, empty_subset, ↓reduceIte, mul_one, rest, linPart, avg_sub, avg_const he,
      avg_lin hn.le (sum_coeff r f), mean, space, sub_self]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
  simpa only [dot, inc, rest, mean, linPart, space, singleton_subset_iff] using
    avg_residual_coord hr hn f i

def Drest (r : ℕ) (f : Finset α → ℝ) (X : Finset α) :=
  D r f X - 0 - linPart r f X

theorem op_rest (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f : Finset α → ℝ)
    {X : Finset α} (hX : X ∈ space r α) :
    op r univ (rest r f) X = Drest r f X := by
  have hc : (univ \ X).card = Fintype.card α-r := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, (mem_powersetCard.mp hX).2]
  have hl : lin (coeff r f) (univ \ X) = -lin (coeff r f) X := by
    rw [lin, sum_outside, sum_coeff, zero_sub]; rfl
  have h : r ≤ (univ \ X).card := hc.symm ▸ (show r ≤ Fintype.card α-r by omega)
  have hp := ratio_pos hr (show r ≤ Fintype.card α-r by omega)
  unfold op rest Drest linPart D K
  rw [avg_sub, avg_sub, avg_const (powersetCard_nonempty.mpr h), restricted_lin _ h, hc, hl,
    card_univ, ← ratio_one]
  field_simp
  ring

theorem van_Drest (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f : Finset α → ℝ) :
    Van univ r 2 (Drest r f) := by
  have hs : 2*r ≤ (univ : Finset α).card := by rwa [card_univ]
  exact (van_op hs (van_rest hr (by omega) f)).congr (fun _ hX => op_rest hr hn f hX)

theorem dot_affine {f g : Finset α → ℝ} {a b : α → ℝ} {m n : ℝ} (hn : r ≤ Fintype.card α)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (hf : Van univ r 2 (fun X => f X - m - lin a X))
    (hg : Van univ r 2 (fun X => g X - n - lin b X)) :
    ip r (fun X => f X - m - lin a X) (fun X => g X - n - lin b X) =
      ip r f g - m * n - ip r (lin a) (lin b) := by
  have he : (space r α).Nonempty := powersetCard_nonempty.mpr (by rwa [card_univ])
  have x := hf.mean (by decide)
  have y := hg.mean (by decide)
  have u := (hf.lin_mul b).mean (by decide)
  have v := (hg.lin_mul a).mean (by decide)
  have z : dot (space r α) (lin b) (lin a) = dot (space r α) (lin a) (lin b) := comm _ _ _
  have w : dot (space r α) g (lin a) = dot (space r α) (lin a) g := comm _ _ _
  unfold ip
  unfold dot at z w ⊢
  simp only [sub_mul, mul_sub, avg_sub, avg_mul_right, avg_mul_left, avg_const he,
    avg_lin hn ha, avg_lin hn hb, space, mul_zero, zero_mul] at x y u v z w ⊢
  linear_combination -u - v - m * y - n * x - z + w

theorem rest_pair (hr : 0 < r) (hn : r < Fintype.card α) (f g : Finset α → ℝ) :
    ip r (rest r f) (rest r g) = cov r f g - linearGram r f g :=
  dot_affine hn.le (sum_coeff r f) (sum_coeff r g) (van_rest hr hn f) (van_rest hr hn g)

theorem first_pair (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f g : Finset α → ℝ) :
    ip r (Drest r f) (rest r g) = ip r (D r f) g - linearGram r f g := by
  have h := dot_affine (r := r) (α := α) (by omega) (sum_coeff r f) (sum_coeff r g)
    (van_Drest hr hn f) (van_rest hr (by omega) g)
  rw [zero_mul, sub_zero] at h
  exact h

theorem second_pair (hr : 0 < r) (hn : 2*r ≤ Fintype.card α) (f g : Finset α → ℝ) :
    ip r (Drest r f) (Drest r g) = ip r (D r f) (D r g) - linearGram r f g := by
  have h := dot_affine (r := r) (α := α) (by omega) (sum_coeff r f) (sum_coeff r g)
    (van_Drest hr hn f) (van_Drest hr hn g)
  rw [zero_mul, sub_zero] at h
  exact h

theorem projected (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α) (f : Finset α → ℝ) :
    Projected r f := by
  have hr' : 0 < r := by omega
  have hs : 2*r ≤ (univ : Finset α).card := by rwa [card_univ]
  have h := higher hr hs _ (van_rest hr' (by omega) f)
  have e : ∀ X ∈ layer r univ, op r univ (rest r f) X = Drest r f X :=
    fun _ hX => op_rest hr' hn f hX
  rw [card_univ, dot_congr e (rest r f),
    dot_congr e (op r univ (rest r f)),
    comm _ (Drest r f) (op r univ (rest r f)), dot_congr e (Drest r f)] at h
  unfold Projected
  dsimp only
  rw [← rest_pair hr' (by omega) f f, ← first_pair hr' hn f f, ← second_pair hr' hn f f]
  exact h

end Erdos1020.Slice
end
end FileChordProjection

/- Erdos1020General/ChordMatrix.lean -/
section FileChordMatrix
/-! Quadratic forms for the four disjoint-average matrix tests, with
arbitrary lists of features and an optional increase of their covariance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {ι α β : Type*} [Fintype ι]

def combo (w : ι → ℝ) (F : ι → β → ℝ) (x : β) := ∑ i, w i * F i x

def form (a b : ι → ℝ) (M : ι → ι → ℝ) := ∑ i, a i * ∑ j, b j * M i j

def MatrixBand (l h : ℝ) (R W Z : ι → ι → ℝ) : Prop :=
  (∀ a, Band l h (form a a R) (form a a W) (form a a Z)) ∧
  ∀ a b, 0 ≤ form a a R + 2 * form b a W + form b b Z

variable [DecidableEq α] [Fintype α] {r : ℕ}

def R (r : ℕ) (F : ι → Finset α → ℝ) (i j : ι) :=
  cov r (F i) (F j) - linearGram r (F i) (F j)

def W (r : ℕ) (F : ι → Finset α → ℝ) (i j : ι) :=
  ip r (D r (F i)) (F j) - linearGram r (F i) (F j)

def Z (r : ℕ) (F : ι → Finset α → ℝ) (i j : ι) :=
  ip r (D r (F i)) (D r (F j)) - linearGram r (F i) (F j)

def FourTests (r : ℕ) (F : ι → Finset α → ℝ) : Prop :=
  ∀ C, (∀ a, form a a (R r F) ≤ form a a C) →
    MatrixBand (lo r (Fintype.card α-r)) (hi r (Fintype.card α-r)) C (W r F) (Z r F)

theorem dot_combo (s : Finset β) (w : ι → ℝ) (F : ι → β → ℝ) (g : β → ℝ) :
    dot s (combo w F) g = ∑ i, w i * dot s (F i) g := by
  unfold combo
  rw [dot_sum univ s (fun i x => w i * F i x)]
  exact sum_congr rfl fun _ _ => scale _ _ _ _

theorem form_dot (s : Finset β) (a b : ι → ℝ) (F G : ι → β → ℝ) :
    form a b (fun i j => dot s (F i) (G j)) = dot s (combo a F) (combo b G) := by
  unfold form
  rw [dot_combo]
  refine sum_congr rfl fun i _ => ?_
  rw [comm s (F i), dot_combo]
  congr 1
  exact sum_congr rfl fun j _ => by rw [comm _ (G j)]

theorem form_block (s : Finset β) (a b : ι → ℝ) (F G : ι → β → ℝ) :
    0 ≤ form a a (fun i j => dot s (F i) (F j)) +
      2 * form b a (fun i j => dot s (G i) (F j)) +
        form b b (fun i j => dot s (G i) (G j)) := by
  rw [form_dot, form_dot, form_dot]
  have h := nonneg s (fun x => combo a F x + combo b G x)
  rw [add, comm _ (combo a F), comm _ (combo b G), add, add,
    comm _ (combo a F) (combo b G)] at h
  linarith only [h]

theorem MatrixBand.inflate {l h : ℝ} {M N P C : ι → ι → ℝ}
    (b : MatrixBand l h M N P) (hl : 0 ≤ l) (hu : 0 ≤ h) (e : ∀ a, form a a M ≤ form a a C) :
    MatrixBand l h C N P := by
  refine ⟨fun a => (b.1 a).inflate hl hu (e a), fun a t => ?_⟩
  linarith only [b.2 a t, e a]

omit [Fintype α] in
theorem van_combo {s : Finset α} (a : ι → ℝ) (F : ι → Finset α → ℝ)
    (h : ∀ i, Van s r 2 (F i)) : Van s r 2 (combo a F) := by
  intro B hB hc
  rw [dot_combo]
  exact sum_eq_zero fun i _ => by rw [h i B hB hc, mul_zero]

omit [Fintype α] in
theorem op_combo (s : Finset α) (a : ι → ℝ) (F : ι → Finset α → ℝ) (X : Finset α) :
    op r s (combo a F) X = combo a (fun i => op r s (F i)) X := by
  unfold op K avg combo
  rw [sum_comm]
  rw [sum_div, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_sum]; ring

theorem matrix_band (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α) (F : ι → Finset α → ℝ) :
    MatrixBand (lo r (Fintype.card α-r)) (hi r (Fintype.card α-r)) (R r F) (W r F) (Z r F) := by
  have hr' : 0 < r := by omega
  have hs : 2*r ≤ (univ : Finset α).card := by rwa [card_univ]
  let P i := rest r (F i)
  let Q i := Drest r (F i)
  have e₁ : R r F = fun i j => dot (space r α) (P i) (P j) :=
    funext fun i => funext fun j => (rest_pair hr' (by omega) _ _).symm
  have e₂ : W r F = fun i j => dot (space r α) (Q i) (P j) :=
    funext fun i => funext fun j => (first_pair hr' hn _ _).symm
  have e₃ : Z r F = fun i j => dot (space r α) (Q i) (Q j) :=
    funext fun i => funext fun j => (second_pair hr' hn _ _).symm
  rw [e₁, e₂, e₃]
  refine ⟨fun a => ?_, fun a b => form_block _ a b P Q⟩
  rw [form_dot, form_dot, form_dot]
  have h := higher hr hs _ (van_combo a P (fun i => van_rest hr' (by omega) (F i)))
  have e : ∀ X ∈ layer r univ, op r univ (combo a P) X = combo a Q X := by
    intro X hX
    rw [op_combo]
    exact sum_congr rfl fun i _ => congrArg (a i * ·) (op_rest hr' hn (F i) hX)
  rw [card_univ, dot_congr e (combo a P), dot_congr e (op r univ (combo a P)),
    comm _ (combo a Q) (op r univ (combo a P)), dot_congr e (combo a Q)] at h
  exact h

theorem four_tests (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α) (F : ι → Finset α → ℝ) :
    FourTests r F := fun _ h =>
  (matrix_band hr hn F).inflate (lo_nonneg _ _) (hi_nonneg _ _) h

end Erdos1020.Slice
end
end FileChordMatrix

/- Erdos1020General/ChordJoint.lean -/
section FileChordJoint
/-! Conditional extra randomness. A feature may depend on the choice of a
deleted point, a threshold, or any finite probability law varying with the
row. Disjoint averages condition on the row, covariances keep the full law. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {ι β γ : Type*} [Fintype ι]

def Positive (M : ι → ι → ℝ) : Prop := ∀ a, 0 ≤ form a a M

def expect [Fintype β] (p f : β → ℝ) : ℝ := ∑ y, p y * f y

variable {α : Type*} [Fintype α] [DecidableEq α] [Fintype β] {r : ℕ}

def cond (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ) (i : ι) (X : Finset α) :=
  expect (p X) (F i X)

def jointR (r : ℕ) (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ) (i j : ι) :=
  let f := cond p F
  avg (space r α) (fun X => expect (p X) (fun y => F i X y * F j X y)) -
    mean r (f i) * mean r (f j) - linearGram r (f i) (f j)

def Joint (r : ℕ) (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ) : Prop :=
  MatrixBand (lo r (Fintype.card α-r)) (hi r (Fintype.card α-r))
    (jointR r p F) (W r (cond p F)) (Z r (cond p F))

theorem Positive.sub_iff (M N : ι → ι → ℝ) :
    Positive (fun i j => M i j - N i j) ↔ ∀ a, form a a N ≤ form a a M := by
  simp only [Positive, form, mul_sub, sum_sub_distrib, sub_nonneg]

theorem Positive.outer (F : ι → ℝ) : Positive (fun i j => F i * F j) := by
  intro a
  unfold form
  simp_rw [mul_left_comm (a _) (F _) _, ← mul_sum, ← mul_assoc, ← sum_mul]
  exact mul_self_nonneg _

theorem Positive.smul {M : ι → ι → ℝ} (h : Positive M) {c : ℝ} (hc : 0 ≤ c) :
    Positive (fun i j => c * M i j) := by
  intro a
  have he : form a a (fun i j => c * M i j) = c * form a a M := by
    unfold form
    simp only [mul_left_comm (a _) c _, ← mul_sum]
  rw [he]
  exact mul_nonneg hc (h a)

theorem Positive.sum (s : Finset γ) (M : γ → ι → ι → ℝ) (h : ∀ x ∈ s, Positive (M x)) :
    Positive (fun i j => ∑ x ∈ s, M x i j) := by
  intro a
  have he : form a a (fun i j => ∑ x ∈ s, M x i j) = ∑ x ∈ s, form a a (M x) := by
    unfold form
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  exact sum_nonneg fun x hx => h _ hx a

theorem Positive.avg (s : Finset γ) (M : γ → ι → ι → ℝ) (h : ∀ x ∈ s, Positive (M x)) :
    Positive (fun i j => EMC.avg s (fun x => M x i j)) := by
  simp only [EMC.avg, div_eq_inv_mul]
  exact (Positive.sum s M h).smul (by positivity)

theorem positive_gram (s : Finset γ) (w : γ → ℝ) (F : ι → γ → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    Positive (fun i j => avg s (fun x => w x * (F i x * F j x))) :=
  Positive.avg s (fun x i j => w x * (F i x * F j x))
    (fun x hx => (Positive.outer (fun i => F i x)).smul (hw x hx))

theorem conditional_covariance {p : β → ℝ} (hp : ∀ y, 0 ≤ p y) (ht : ∑ y, p y = 1)
    (F : ι → β → ℝ) :
    Positive (fun i j => expect p (fun y => F i y * F j y) -
      expect p (F i) * expect p (F j)) := by
  let m i := expect p (F i)
  have he (i j : ι) :
      expect p (fun y => F i y * F j y) - expect p (F i) * expect p (F j) =
        ∑ y, p y * ((F i y - m i) * (F j y - m j)) := by
    have e₁ : ∑ y, p y * F i y = m i := rfl
    have e₂ : ∑ y, p y * F j y = m j := rfl
    have e (y : β) : p y * ((F i y - m i) * (F j y - m j)) =
        p y * (F i y * F j y) - p y * F i y * m j -
        p y * F j y * m i + p y * (m i * m j) := by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ht, e₁, e₂]
    change _ - m i * m j = _
    unfold expect
    ring
  simp_rw [he]
  exact Positive.sum univ (fun y i j => p y * ((F i y - m i) * (F j y - m j)))
    (fun y _ => (Positive.outer (fun i => F i y - m i)).smul (hp y))

theorem joint (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α)
    (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ)
    (hp : ∀ X ∈ space r α, ∀ y, 0 ≤ p X y) (ht : ∀ X ∈ space r α, ∑ y, p X y = 1) :
    Joint r p F := by
  apply four_tests hr hn (cond p F)
  apply (Positive.sub_iff _ _).mp
  unfold jointR R cov ip dot cond
  simp only [sub_sub_sub_cancel_right, ← avg_sub]
  exact Positive.avg (space r α)
    (fun X i j => expect (p X) (fun y => F i X y * F j X y) -
      expect (p X) (F i X) * expect (p X) (F j X))
    (fun X hX => conditional_covariance (hp X hX) (ht X hX) (fun i => F i X))

end Erdos1020.Slice
end
end FileChordJoint
