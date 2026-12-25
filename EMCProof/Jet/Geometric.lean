module

public import EMCProof.Jet.Series

@[expose] public section

/-! Geometric sums for rectangular coefficient masks. -/
namespace EMCProof.Jet
open Finset

def geometricBits (b n : ℕ) := (b^n-1)/(b-1)
def pad (d : Degree) (c : ℕ) := c * geometricBits B d.len
def mask (d l : Degree) (c : ℕ) :=
  c * geometricBits B (min d.pitch (l.x+1)) *
    geometricBits (B^d.pitch) (min (d.y+d.y+1) (l.y+1))

theorem geometricBits_eq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    geometricBits b n = ∑ i ∈ range n, b^i := by
  have r : (∑ i ∈ range n, b^i) * (b-1)+1 = b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,pow_succ]
      have l : b^n * (b-1) + b^n = b^n*b := by
        calc
          _ = b^n*(b-1+1) := by ring
          _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      omega
  unfold geometricBits
  rw [← r,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega : 0 < b-1)]

theorem pad_eq (d : Degree) (c : ℕ) :
    pad d c = put d (fun _ => c) := by
  rw [pad,geometricBits_eq large,mul_sum,put]

theorem row_mask (n r c : ℕ) :
    (∑ i ∈ range n, (if i ≤ r then c else 0) * B^i) =
      c * ∑ i ∈ range (min n (r+1)), B^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases m : n ≤ r
    · rw [ite_eq_left m,min_eq_left (by omega : n ≤ r+1),
        min_eq_left (by omega : n+1 ≤ r+1),sum_range_succ,mul_add]
    simp [m,min_eq_right (show r+1 ≤ n by omega),min_eq_right (show r+1 ≤ n+1 by omega)]

theorem mask_step (d l : Degree) (c n : ℕ) :
    (∑ i ∈ range (d.pitch*n), (if d.In l i then c else 0) * B^i) =
      (c * ∑ i ∈ range (min d.pitch (l.x+1)), B^i) *
        ∑ j ∈ range (min n (l.y+1)), (B^d.pitch)^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have pos := d.pitch_pos
    have step (j : ℕ) (hj : j ∈ range d.pitch) :
        d.In l (d.pitch*n+j) ↔ j ≤ l.x ∧ n ≤ l.y := by
      have t := mem_range.mp hj
      rw [Degree.In,add_comm (d.pitch*n) j,Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ pos,Nat.mod_eq_of_lt t,Nat.div_eq_of_lt t,zero_add]
    by_cases e : n ≤ l.y
    · rw [min_eq_left (by omega : n ≤ l.y+1),min_eq_left (by omega : n+1 ≤ l.y+1),
        sum_range_succ,mul_add]
      congr 1
      rw [← row_mask,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      simp only [step i hi,e,and_true,pow_mul,pow_add]
      ring
    rw [min_eq_right (by omega : l.y+1 ≤ n),min_eq_right (by omega : l.y+1 ≤ n+1)]
    apply add_eq_left.mpr
    exact sum_eq_zero fun i hi => by simp [step i hi,e]

theorem mask_eq (d l : Degree) (c : ℕ) :
    mask d l c = put d (fun i => if d.In l i then c else 0) := by
  have high : 2 ≤ B^d.pitch :=
    large.trans (by simpa using Nat.pow_le_pow_right pos d.pitch_pos)
  rw [mask,geometricBits_eq large,geometricBits_eq high,put,Degree.len,mask_step]
end EMCProof.Jet
