module

public import EMCProof.Geometry

@[expose] public section

/-!
An exterior law shared by the conditional mean of the first projection
and the slack on admissible rows.  The norm bound is stated for arbitrary
tests, so it gives a positive Gram extension in every finite basis.
-/
open Finset EMC Erdos1020 Erdos1020.Slice Erdos1020.Slice.Traces
noncomputable section
namespace EMCProof
namespace Exterior
variable {α : Type*} {A B : Finset α} {w g : α → ℝ} {u : ℝ}

def mu (A : Finset α) (w z : α → ℝ) := avg A (fun i => w i * z i) / avg A w

theorem mul_mu (p : 0 < avg A w) (z : α → ℝ) :
    avg A w * mu A w z = avg A fun i => w i * z i := mul_div_cancel₀ _ p.ne'

theorem mu_const (p : 0 < avg A w) (a : ℝ) : mu A w (fun _ => a) = a := by
  apply mul_left_cancel₀ p.ne'
  rw [mul_mu p,avg_mul_right]

theorem mu_add (A : Finset α) (w f g : α → ℝ) :
    mu A w (fun i => f i + g i) = mu A w f + mu A w g := by
  simp only [mu,mul_add,avg_add,add_div]

theorem mu_mul (A : Finset α) (w f : α → ℝ) (a : ℝ) :
    mu A w (fun i => a * f i) = a * mu A w f := by
  unfold mu
  simp_rw [mul_left_comm (w _) a]
  rw [avg_mul_left,mul_div_assoc]

theorem second (hw : ∀ i ∈ A, 0 ≤ w i) (p : 0 < avg A w) (z : α → ℝ) :
    avg A w * (mu A w z)^2 ≤ avg A fun i => w i * z i^2 := by
  let m := mu A w z
  have h : 0 ≤ avg A (fun i => w i * z i^2 - (2*m)*(w i*z i) + w i*m^2) := by
    refine Draw.nonneg_average _ fun i hi => ?_
    linarith only [mul_nonneg (hw i hi) (sq_nonneg (z i - m))]
  rw [avg_add,avg_sub,avg_mul_left,avg_mul_right,← mul_mu p z] at h
  unfold m at h
  linarith only [h]

theorem shift (p : 0 < avg A w) (z : α → ℝ) (a : ℝ) :
    mu A w (fun i => z i - a) = mu A w z - a := by
  simp only [sub_eq_add_neg, mu_add, mu_const p]

theorem covariance (hw : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1)
    (hu : 0 < u) (hp : u ≤ avg A w) (z : α → ℝ) :
    u * (mu A w z - avg A z)^2 ≤ (1-u) * avg A (fun i => (z i - avg A z)^2) := by
  let m := avg A w
  have p : 0 < m := hu.trans_le hp
  have ne : A.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    simp [m,hem,avg] at p
  let y := fun i => z i - avg A z
  have z0 : avg A y = 0 := by
    unfold y
    rw [avg_sub,avg_const ne,sub_self]
  have u0 : 0 ≤ avg A (fun i => y i^2) := Draw.nonneg_average _ fun i _ => sq_nonneg _
  have w0 : avg A (fun i => (w i-m)^2) ≤ m*(1-m) := by
    have h : avg A (fun i => (w i-m)^2) ≤ avg A (fun i => w i-2*m*w i+m^2) := by
      refine avg_mono fun i hi => ?_
      linarith only [mul_nonneg (hw i hi).1 (sub_nonneg.mpr (hw i hi).2)]
    rw [avg_add,avg_sub,avg_mul_left,avg_const ne] at h
    unfold m at *
    linarith only [h]
  have e : avg A (fun i => (w i-m)*y i) = m*(mu A w z-avg A z) := by
    simp only [sub_mul,avg_sub,avg_mul_left,z0,mul_zero,sub_zero]
    rw [← mul_mu p, show y = (fun i => z i-avg A z) from rfl, shift p]
  have v := (Draw.cauchy A (fun i => w i-m) y).trans
    (mul_le_mul_of_nonneg_right w0 u0)
  rw [e] at v
  have h : m * (mu A w z-avg A z)^2 ≤ (1-m)*avg A (fun i => y i^2) := by
    apply le_of_mul_le_mul_left _ p
    linarith only [v]
  exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans
    (h.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hp _) u0))

theorem domination (sub : A ⊆ B) (hw : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ g i)
    (hg : ∀ i ∈ B, 0 ≤ g i) (hu : 0 < u) (hp : u ≤ avg A w) (z : α → ℝ) :
    ((A.card:ℝ)/B.card)*u*mu A w z^2 ≤ avg B (fun i => g i * z i^2) := by
  have h := second (fun i hi => (hw i hi).1) (hu.trans_le hp) z
  have q := (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans h
  have le : (∑ i ∈ A, w i*z i^2) ≤ ∑ i ∈ B, g i*z i^2 := by
    refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi).2 (sq_nonneg _))
      (sum_le_sum_of_subset_of_nonneg sub fun i hi _ => mul_nonneg (hg i hi) (sq_nonneg _))
  have hsum (f : α → ℝ) : (A.card:ℝ) * avg A f = ∑ i ∈ A, f i := by
    by_cases n : A.Nonempty
    · unfold avg
      exact mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr n).ne')
    simp [Finset.not_nonempty_iff_eq_empty.mp n]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _))
  rwa [hsum]
end Exterior

theorem floor_positive (s k : ℕ) : 0 < extFloor s k := by
  unfold extFloor
  split_ifs <;> norm_num

variable {s k n : ℕ} {G : Family n} {H : Row n → ℝ}

theorem Candidate.project (h : Candidate s k G H) (z : Row n → ℝ) :
    let V := layer k (ext n (s+1))
    let w := gain s k G H
    ((V.card:ℝ)/(space k (Fin n)).card)*extFloor s k*(Exterior.mu V w z)^2 ≤
      mean k (fun X => ind G X * z X^2) := by
  have p := initial h.centres h.rank h.population
  exact Exterior.domination (fun _ m => in_space m)
    (fun _ m => p.gain_range h.obstruction.toPair m)
    (fun X _ => (ind_range G X).1) (floor_positive _ _) h.outside.le z

theorem Candidate.variance (h : Candidate s k G H) (z : Row n → ℝ) :
    let V := layer k (ext n (s+1))
    let w := gain s k G H
    extFloor s k * (Exterior.mu V w z - avg V z)^2 ≤
      (1-extFloor s k) * avg V (fun X => (z X-avg V z)^2) := by
  have p := initial h.centres h.rank h.population
  apply Exterior.covariance _ (floor_positive _ _) h.outside.le z
  intro X hx
  have b := p.gain_range h.obstruction.toPair hx
  exact ⟨b.1,b.2.trans (ind_range G X).2⟩

theorem Candidate.mean_slack (h : Candidate s k G H) :
    0 ≤ Exterior.mu (layer k (ext n (s+1))) (gain s k G H) (slack s k G H) := by
  have p := initial h.centres h.rank h.population
  apply div_nonneg _ ((floor_positive _ _).trans h.outside).le
  refine Draw.nonneg_average _ fun X hx => ?_
  obtain ⟨l,u⟩ := p.gain_range h.obstruction.toPair hx
  by_cases a : X ∈ G
  · exact mul_nonneg l (p.prices h.obstruction.toPair h.previous.rows X a).1
  have w : gain s k G H X = 0 := le_antisymm (by simpa [ind,a] using u) l
  rw [w,zero_mul]

end EMCProof
