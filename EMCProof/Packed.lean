module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
A single multiplication gives an entire scalar product of two rows.
The no-carry condition is checked from the sum of the unsigned digits of each row.
-/
namespace EMCProof.Packed
open Finset

def digit (b k a : ℕ) : ℕ := a / b ^ k % b

theorem digit_sum {ι : Type*} (s : Finset ι) (b k : ℕ) (a d : ι → ℕ)
    (small : (∑ i ∈ s, a i) < b) :
    digit b k (∑ i ∈ s, a i * b ^ d i) =
      ∑ i ∈ s, if d i = k then a i else 0 := by
  induction k generalizing a d
  all_goals
    let l := fun i => if d i = 0 then a i else 0
    let u := fun i => if d i = 0 then 0 else a i
    have low : (∑ i ∈ s, l i) < b :=
      lt_of_le_of_lt (sum_le_sum fun i _ => by unfold l; split <;> simp) small
    have high : (∑ i ∈ s, u i) < b :=
      lt_of_le_of_lt (sum_le_sum fun i _ => by unfold u; split <;> simp) small
    have split : (∑ i ∈ s, a i * b ^ d i) = (∑ i ∈ s, l i) +
        b * ∑ i ∈ s, u i * b ^ (d i - 1) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold l u
      cases d i with
      | zero => simp
      | succ n => simp [pow_succ]; ring
    rw [split]
  case zero =>
    simp only [digit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low]
    rfl
  case succ k ih =>
    have pos : 0 < b := lt_of_le_of_lt (Nat.zero_le _) small
    unfold digit
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt low, zero_add]
    change digit b k _ = _
    rw [ih u (fun i => d i - 1) high]
    refine sum_congr rfl fun i _ => ?_
    unfold u
    cases d i <;> simp
theorem read (b n a : ℕ) :
    (∑ i ∈ range n, digit b i a * b ^ i) + a / b ^ n * b ^ n = a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc, pow_succ, ← Nat.div_div_eq_div_mul]
    calc
      _ = (∑ i ∈ range n, digit b i a * b ^ i) +
           (b * (a / b ^ n / b) + a / b ^ n % b) * b ^ n := by
        unfold digit
        ring
      _ = a := by rw [Nat.div_add_mod]; exact ih

def stats (b x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n+1 =>
    let p := stats b x n
    let a := digit b n x
    (p.1 * b + a, p.2 + a)

theorem stats_first (b x n : ℕ) :
    (stats b x n).1 = ∑ i ∈ range n, digit b i x * b ^ (n - 1 - i) := by
  induction n with
  | zero => simp [stats]
  | succ n ih =>
    simp only [stats, ih, sum_range_succ, sum_mul]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    have t : n - i = n - 1 - i + 1 := by have := mem_range.mp hi; omega
    rw [t, pow_succ, mul_assoc]

theorem stats_second (b x n : ℕ) :
    (stats b x n).2 = ∑ i ∈ range n, digit b i x := by
  induction n with
  | zero => simp [stats]
  | succ n ih => simp [stats, ih, sum_range_succ]

def Valid (b n cap x : ℕ) : Prop := x < b ^ n ∧ (stats b x n).2 ≤ cap

instance (b n cap x : ℕ) : Decidable (Valid b n cap x) :=
  inferInstanceAs (Decidable (x < b ^ n ∧ (stats b x n).2 ≤ cap))

def udot (b n x y : ℕ) : ℕ :=
  digit b (n-1) (x * (stats b y n).1)

theorem udot_eq {b n cap x y : ℕ} (hn : 0 < n) (hc : cap * cap < b)
    (hx : Valid b n cap x) (hy : Valid b n cap y) :
    udot b n x y = ∑ i ∈ range n, digit b i x * digit b i y := by
  have ex := read b n x
  rw [Nat.div_eq_of_lt hx.1, zero_mul, add_zero] at ex
  let s := range n ×ˢ range n
  let f : ℕ × ℕ → ℕ := fun t => digit b t.1 x * digit b t.2 y
  let d : ℕ × ℕ → ℕ := fun t => t.1 + (n-1-t.2)
  have small : (∑ i ∈ s, f i) < b := by
    unfold s f
    rw [sum_product]
    simp only [← mul_sum, ← sum_mul, ← stats_second]
    exact lt_of_le_of_lt (Nat.mul_le_mul hx.2 hy.2) hc
  have prod : x * (stats b y n).1 = ∑ i ∈ s, f i * b ^ d i := by
    calc
      _ = (∑ i ∈ range n, digit b i x * b ^ i) * (stats b y n).1 :=
        congrArg (· * (stats b y n).1) ex.symm
      _ = _ := by
        unfold s f d
        rw [stats_first, sum_product, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [pow_add]
        ring
  rw [udot, prod, digit_sum s b (n-1) f d small]
  unfold s d f
  rw [sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · have : i + (n - 1 - i) = n - 1 := by have := mem_range.mp hi; omega
    simp [this]
  intro j hj hne
  have : i + (n - 1 - j) ≠ n - 1 := by have := mem_range.mp hj; omega
  simp [this]

def dot (b n offset x y : ℕ) : ℤ :=
  (udot b n x y : ℤ) + ↑(n*offset*offset) -
    ↑(offset * ((stats b x n).2 + (stats b y n).2))

theorem dot_eq {b n cap x y : ℕ} (hn : 0 < n) (hc : cap * cap < b)
    (hx : Valid b n cap x) (hy : Valid b n cap y) (offset : ℕ) :
    dot b n offset x y = ∑ i ∈ range n,
       ((digit b i x : ℤ) - offset) * ((digit b i y : ℤ) - offset) := by
  rw [dot, udot_eq hn hc hx hy, stats_second, stats_second]
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, sub_mul, mul_sub, sum_sub_distrib,
    ← sum_mul, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  ring

def PSD {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) : Prop :=
  ∀ z : ι → ℝ, 0 ≤ ∑ i, ∑ j, z i * z j * A i j

theorem nonneg {ι : Type*} [Fintype ι] {b n cap : ℕ} {A : ι → ι → ℝ}
    (ha : PSD A) (hn : 0 < n) (hc : cap * cap < b) (offset : ℕ)
    (X : ι → ℕ) (hx : ∀ i, Valid b n cap (X i)) :
    0 ≤ ∑ i, ∑ j, (dot b n offset (X i) (X j) : ℝ) * A i j := by
  simp only [dot_eq hn hc (hx _) (hx _), Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm_cycle]
  exact sum_nonneg fun k _ => ha (fun i => ((digit b k (X i) : ℤ) - offset : ℤ))

end EMCProof.Packed
