module

public import EMCProof.Packed
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Rectangular coefficient arrays read as base-B integers. The semantics allow
unbounded digits until a rounding or comparison actually asks for digits.
Only multiplication needs a bound on the exponents in the first coordinate.
-/
namespace EMCProof.Jet
open Finset
def B : ℕ := 2^192
def S : ℕ := 2^64
def H : ℕ := 2^178

theorem large : 2 ≤ B := by decide
theorem pos : 0 < B := by decide
theorem scalePos : 0 < S := by decide

structure Degree where
  x : ℕ
  y : ℕ
  deriving Repr, DecidableEq
namespace Degree
def twice (d : Degree) : Degree := ⟨d.x+d.x,d.y+d.y⟩
def half (d : Degree) : Degree := ⟨d.x/2,d.y/2⟩
def pitch (d : Degree) := d.x+d.x+1
def len (d : Degree) := d.pitch*(d.y+d.y+1)
theorem pitch_pos (d : Degree) : 0 < d.pitch := Nat.succ_pos _
theorem len_pos (d : Degree) : 0 < d.len := Nat.mul_pos d.pitch_pos (Nat.succ_pos _)
theorem len_zero (d : Degree) : 0 ∈ range d.len := mem_range.mpr d.len_pos
def In (d l : Degree) (i : ℕ) := i % d.pitch ≤ l.x ∧ i / d.pitch ≤ l.y
instance (d l : Degree) (i : ℕ) : Decidable (d.In l i) :=
  inferInstanceAs (Decidable (i % d.pitch ≤ l.x ∧ i / d.pitch ≤ l.y))
theorem origin (d l : Degree) : d.In l 0 := by simp [In]
theorem inside {d : Degree} {i : ℕ} (a : d.In d.twice i) : i < d.len := by
  rw [len,Nat.mul_comm,← Nat.div_lt_iff_lt_mul d.pitch_pos]
  exact Nat.lt_succ_of_le a.2

theorem together {d : Degree} {i j : ℕ} (a : d.In d i) (b : d.In d j) :
    (i+j)%d.pitch = i%d.pitch + j%d.pitch ∧
    (i+j)/d.pitch = i/d.pitch + j/d.pitch := by
  have le : i%d.pitch + j%d.pitch < d.pitch := Nat.lt_succ_of_le (Nat.add_le_add a.1 b.1)
  have e : i+j = (i%d.pitch + j%d.pitch) + d.pitch*(i/d.pitch + j/d.pitch) := by
    rw [Nat.mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
  rw [e,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt le, Nat.add_mul_div_left _ _ d.pitch_pos,
    Nat.div_eq_of_lt le,zero_add]
  exact ⟨rfl,rfl⟩
theorem summed {d : Degree} {i j : ℕ} (a : d.In d i) (b : d.In d j) :
    d.In d.twice (i+j) := by
  rw [In,(together a b).1,(together a b).2]
  exact ⟨Nat.add_le_add a.1 b.1,Nat.add_le_add a.2 b.2⟩

theorem liftHalf {d : Degree} {i : ℕ} (h : d.In d.half i) : d.In d i := by
  simp only [In,half] at *
  omega

theorem plusHalf {d : Degree} {i j : ℕ} (a : d.In d.half i) (b : d.In d.half j) :
    d.In d (i+j) := by
  rw [In,(together (liftHalf a) (liftHalf b)).1,(together (liftHalf a) (liftHalf b)).2]
  simp only [In,half] at *
  omega

theorem liftFull {d : Degree} {i : ℕ} (h : d.In d i) : d.In d.twice i :=
  ⟨h.1.trans (Nat.le_add_right _ _),h.2.trans (Nat.le_add_right _ _)⟩
end Degree

structure At where
  d : Degree
  u : ℝ
  v : ℝ
  hu : |u| ≤ 1
  hv : |v| ≤ 1

noncomputable section
def At.mono (t : At) (i : ℕ) : ℝ :=
  t.u ^ (i%t.d.pitch) * t.v ^ (i/t.d.pitch)
theorem At.unit (t : At) : t.mono 0 = 1 := by simp [mono]
theorem At.limited (t : At) (i : ℕ) : |t.mono i| ≤ 1 := by
  rw [mono,abs_mul,abs_pow,abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) t.hv)).trans
    (pow_le_one₀ (abs_nonneg _) t.hu)
theorem At.multiplicative {t : At} {i j : ℕ} (a : t.d.In t.d i) (b : t.d.In t.d j) :
    t.mono (i+j) = t.mono i * t.mono j := by
  simp only [mono,(Degree.together a b).1,(Degree.together a b).2,pow_add]
  ring

def put (d : Degree) (f : ℕ → ℕ) := ∑ i ∈ range d.len, f i * B^i
def size (d : Degree) (f : ℕ → ℕ) := ∑ i ∈ range d.len, f i
def val (t : At) (f : ℕ → ℕ) := ∑ i ∈ range t.d.len, (f i:ℝ)*t.mono i

/-- Nonnegative coefficients, total coefficient mass, actual value. -/
structure Given (t : At) (l : Degree) (a m : ℕ) (x : ℝ) : Prop where
  expansion : ∃ f : ℕ → ℕ, (∀ i ∈ range t.d.len, f i ≠ 0 → t.d.In l i) ∧
    a = put t.d f ∧ m = size t.d f ∧ x = val t f

variable {t : At} {l l' : Degree} {a b m n : ℕ} {x y : ℝ}

theorem Given.bound (h : Given t l a m x) : |x| ≤ (m:ℝ) := by
  obtain ⟨f,_,rfl,rfl,rfl⟩ := h.expansion
  rw [size,val,Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (t.limited i)

theorem Given.weaken (h : Given t l a m x) (k : ∀ i, t.d.In l i → t.d.In l' i) :
    Given t l' a m x := by
  obtain ⟨f,w,rfl,rfl,rfl⟩ := h.expansion
  exact ⟨f,fun i hi ne => k _ (w i hi ne),rfl,rfl,rfl⟩

theorem Given.single (t : At) (l : Degree) (a : ℕ) : Given t l a a a := by
  let f (i : ℕ) := if i = 0 then a else 0
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i _ hi
    by_cases e : i = 0
    · rw [e]; exact Degree.origin _ _
    simp [f,e] at hi
  · simp [put,f,t.d.len_pos]
  · simp [size,f,t.d.len_pos]
  · simp [val,f,t.d.len_pos,At.unit]

theorem Given.plus (h : Given t l a m x) (k : Given t l b n y) :
    Given t l (a+b) (m+n) (x+y) := by
  obtain ⟨f,w,rfl,rfl,rfl⟩ := h.expansion
  obtain ⟨g,z,rfl,rfl,rfl⟩ := k.expansion
  refine ⟨fun i => f i + g i,?_,?_,?_,?_⟩
  · intro i e u
    by_cases p : f i = 0
    · exact z i e (by simpa [p] using u)
    exact w i e p
  all_goals simp [put,size,val,add_mul,sum_add_distrib]

theorem Given.scale (c : ℕ) (h : Given t l a m x) :
    Given t l (c*a) (c*m) (c*x) := by
  obtain ⟨f,w,rfl,rfl,rfl⟩ := h.expansion
  refine ⟨fun i => c*f i,?_,?_,?_,?_⟩
  · intro i e u
    exact w i e (right_ne_zero_of_mul u)
  all_goals simp [put,size,val,mul_sum,mul_assoc]

theorem push {ι : Type*} (s : Finset ι) (v p : ι → ℕ)
    (e : ∀ i ∈ s, v i ≠ 0 → p i < t.d.len ∧ t.d.In l (p i)) :
    Given t l (∑ i ∈ s, v i*B^(p i)) (∑ i ∈ s, v i) (∑ i ∈ s, (v i:ℝ)*t.mono (p i)) := by
  let f (j : ℕ) := ∑ i ∈ s, if p i = j then v i else 0
  refine ⟨f,?_,?_,?_,?_⟩
  · intro j _ ne
    by_contra hn
    apply ne
    refine sum_eq_zero fun i hi => ?_
    split
    · rename_i r
      by_contra m
      exact hn (r ▸ (e i hi m).2)
    rfl
  · rw [put]
    simp only [f,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    by_cases q : v i = 0
    · simp [q]
    simp [(e i hi q).1]
  · rw [size]
    unfold f
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    by_cases q : v i = 0
    · simp [q]
    simp [(e i hi q).1]
  · rw [val]
    simp only [f,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    by_cases q : v i = 0
    · simp [q]
    simp [(e i hi q).1]

theorem Given.times (h : Given t l a m x) (k : Given t l b n y)
    (small : ∀ i, t.d.In l i → t.d.In t.d i)
    (endpts : ∀ i j, t.d.In l i → t.d.In l j → t.d.In l' (i+j)) :
    Given t l' (a*b) (m*n) (x*y) := by
  obtain ⟨f,w,rfl,rfl,rfl⟩ := h.expansion
  obtain ⟨g,z,rfl,rfl,rfl⟩ := k.expansion
  let u := range t.d.len ×ˢ range t.d.len
  let v (i : ℕ × ℕ) := f i.1 * g i.2
  let p (i : ℕ × ℕ) := i.1+i.2
  have cond (i) (hi : i ∈ u) (e : v i ≠ 0) :
      t.d.In l i.1 ∧ t.d.In l i.2 :=
    ⟨w _ (mem_product.mp hi).1 (left_ne_zero_of_mul e),
      z _ (mem_product.mp hi).2 (right_ne_zero_of_mul e)⟩
  have hp := push (l := l') (t := t) u v p (fun i hi e =>
    ⟨Degree.inside (Degree.summed (small _ (cond i hi e).1) (small _ (cond i hi e).2)),
       endpts _ _ (cond i hi e).1 (cond i hi e).2⟩)
  have c : put t.d f * put t.d g = ∑ i ∈ u, v i * B^p i := by
    rw [put,put,sum_product,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [v,p,pow_add]
    ring
  have d : size t.d f * size t.d g = ∑ i ∈ u, v i := by
    simp only [size,u,v,sum_product,sum_mul,mul_sum]
    exact sum_comm
  have r : val t f * val t g = ∑ i ∈ u, (v i:ℝ)*t.mono (p i) := by
    rw [val,val,sum_product,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    by_cases e : f i * g j = 0
    · rcases mul_eq_zero.mp e with a|a <;> simp [a,v]
    rw [show p (i,j) = i+j from rfl, At.multiplicative (small _ (w _ hi (left_ne_zero_of_mul e)))
      (small _ (z _ hj (right_ne_zero_of_mul e)))]
    simp only [v,Nat.cast_mul]
    ring
  rw [c,d,r]
  exact hp

end
end EMCProof.Jet
