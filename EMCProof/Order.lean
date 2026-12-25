module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The last inequality with a cut variable is equivalent to the marked cubic estimate
of R. Hjulskov (Finite Matching, eq:cubic, Lean theorem Frame.cubic).
Here we retain the exterior second moment, with a two-sum identity for the remainder.
-/
namespace EMCProof.Order
open Finset
noncomputable section
variable {ι : Type*} (C V : Finset ι) (p U : ℝ) (t : ι → ℝ)

def loss := p * ∑ i ∈ C, (U - t i)

def cross := p * ∑ i ∈ C, (U - t i) * t i

def square := p * ∑ i ∈ V, t i ^ 2

def cubic := p * ((∑ i ∈ C, (U-t i) * t i ^ 2) +
  ∑ i ∈ V, (U-t i) * t i ^ 2)

def inside := ∑ i ∈ C, ∑ j ∈ C, (U-t i) * (U-t j) * (t i-t j)^2

def across := ∑ i ∈ C, ∑ j ∈ V, (U-t i) * (t i-t j) * t j^2

private theorem within_identity :
    2 * (loss C p U t * (p * ∑ i ∈ C, (U-t i) * t i^2) - cross C p U t ^ 2)
      = p^2 * inside C U t := by
  let d := fun i => U - t i
  have a : inside C U t =
      (∑ i ∈ C, d i * t i^2) * (∑ j ∈ C, d j) +
        (∑ i ∈ C, d i) * (∑ j ∈ C, d j * t j^2) -
        (∑ i ∈ C, d i*t i) * (∑ j ∈ C, d j*t j) -
        (∑ i ∈ C, d i*t i) * (∑ j ∈ C, d j*t j) := by
    unfold inside
    simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold d
    ring
  rw [a]
  unfold d loss cross
  ring

private theorem across_identity :
    loss C p U t * (p * ∑ j ∈ V, (U-t j) * t j^2) -
      (U*loss C p U t - cross C p U t) * square V p t
      = p^2 * across C V U t := by
  let d := fun i => U - t i
  have h : U * loss C p U t - cross C p U t = p * ∑ i ∈ C, d i ^ 2 := by
    unfold loss cross
    rw [mul_left_comm, ← mul_sub, mul_sum, ← sum_sub_distrib]
    refine congrArg (p * ·) (sum_congr rfl fun i _ => ?_)
    unfold d
    ring
  have g : across C V U t =
      (∑ i ∈ C, d i) * (∑ j ∈ V, d j * t j^2) -
      (∑ i ∈ C, d i ^ 2) * (∑ j ∈ V, t j^2) := by
    unfold across
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold d
    ring
  rw [h,g]
  unfold d loss square
  ring

theorem identity :
    2 * (loss C p U t * cubic C V p U t -
      (square V p t - cross C p U t)^2 -
      (U * loss C p U t - (square V p t - cross C p U t)) * square V p t) =
      p^2 * (inside C U t + 2 * across C V U t) := by
  have a := within_identity C p U t
  have b := across_identity C V p U t
  unfold cubic
  linear_combination a + 2 * b

theorem rearrangement (top : ∀ i ∈ C, t i ≤ U)
    (ord : ∀ i ∈ C, ∀ j ∈ V, t j ≤ t i) :
    (square V p t - cross C p U t)^2 +
      (U * loss C p U t - (square V p t - cross C p U t)) * square V p t
      ≤ loss C p U t * cubic C V p U t := by
  have a : 0 ≤ inside C U t := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (top i hi)) (sub_nonneg.mpr (top j hj)))
      (sq_nonneg _)
  have b : 0 ≤ across C V U t := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (top i hi))
      (sub_nonneg.mpr (ord i hi j hj))) (sq_nonneg _)
  have h := mul_nonneg (sq_nonneg p) (add_nonneg a (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) b))
  rw [← identity C V p U t] at h
  linarith only [h]

theorem cut (hp : 0 ≤ p) {z : ℝ} (hz : 0 ≤ z) (le : z ≤ U) (top : ∀ i ∈ C, t i ≤ U)
    (lo : ∀ i ∈ C, z ≤ t i) (hi : ∀ i ∈ V, t i ≤ z) :
    U^2 * loss C p U t - (U-z) *
      (U * loss C p U t - (square V p t - cross C p U t))
      ≤ cubic C V p U t := by
  have first : z * loss C p U t ≤ cross C p U t := by
    unfold loss cross
    rw [mul_left_comm, mul_sum]
    apply mul_le_mul_of_nonneg_left _ hp
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm z]
    exact mul_le_mul_of_nonneg_left (lo _ hi) (sub_nonneg.mpr (top i hi))
  have second : z * cross C p U t + (U-z)*square V p t ≤ cubic C V p U t := by
    unfold cubic cross square
    rw [mul_left_comm z, mul_left_comm (U-z), ← mul_add, mul_sum, mul_sum]
    apply mul_le_mul_of_nonneg_left _ hp
    refine add_le_add (sum_le_sum fun i h => ?_) (sum_le_sum fun i h => ?_)
    · have h' := mul_nonneg (mul_nonneg (sub_nonneg.mpr (top i h)) (sub_nonneg.mpr (lo i h)))
        (le_trans hz (lo i h))
      linarith only [h']
    · exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hi i h) _) (sq_nonneg _)
  linarith only [second, mul_le_mul_of_nonneg_left first (hz.trans le)]

def q2 (z : ι → ℝ) := p * ((∑ i ∈ C, z i^2) + ∑ i ∈ V, z i^2)

theorem shift (z : ι → ℝ) (b : ℝ)
    (hz : (∑ i ∈ C, z i) + ∑ j ∈ V, z j = 0)
    (hb : (C.card : ℝ) * (U-b) = V.card*b) :
    square V p (fun i => z i + b) - cross C p U (fun i => z i + b)
      = q2 C V p z - U*(p * ∑ i ∈ C, z i) := by
  have f (W : Finset ι) :
      (∑ i ∈ W, (z i + b)^2) = ∑ i ∈ W, z i^2 +
        2*b*(∑ i ∈ W, z i) + W.card*b^2 := by
    simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  have g : (∑ i ∈ C, (U-(z i+b))*(z i+b)) =
      U*((∑ i ∈ C, z i) + C.card*b) - ∑ i ∈ C, (z i+b)^2 := by
    simp only [sub_mul, ← sq, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const,
      nsmul_eq_mul]
  unfold square cross q2
  rw [g,f,f]
  linear_combination (2*p*b)*hz - (p*b)*hb
end
end EMCProof.Order
