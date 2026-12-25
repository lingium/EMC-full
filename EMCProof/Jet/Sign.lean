module

public import EMCProof.Jet.Enclose

@[expose] public section

namespace EMCProof.Jet
open Finset
variable {t : At} {l : Degree} {a b : Box} {x y : ℝ}

theorem Has.limit (h : Has t l a x) (z : a.bad = 0) : |x| ≤ (a.mass:ℝ) := by
  obtain ⟨_,_,_,_,f,g,r,s⟩ := h z
  have p := f.nonneg g
  exact abs_le.mpr ⟨by linarith only [p.1,r],by linarith only [p.2,s]⟩

theorem Has.sign (e : Suitable t.d) (h : Has t l a x) (z : a.bad = 0) (c : a.mass < H)
    (known : Bool) :
    (if known then x else |x|) + 2*(gain t.d known a.pos a.neg:ℝ) ≤ a.mass := by
  obtain ⟨m,n,p,q,v,w,r,s⟩ := h z
  have u : m+n ≤ a.mass := by
    have e : (m:ℝ)+n ≤ a.mass := by linarith only [r,s]
    exact_mod_cast e
  obtain ⟨f,_,eq,rfl,rfl⟩ := v.expansion
  obtain ⟨g,_,eg,rfl,rfl⟩ := w.expansion
  rw [eq,eg,gain_eq e known (by omega) (by omega)]
  have o := residual t f g known
  cases known
  · simp only [Bool.false_eq_true,ite_false] at o ⊢
    obtain ⟨j,k⟩ := abs_le.mp (show |val t f-val t g| ≤
        (size t.d f:ℝ)+size t.d g-2*size t.d (meet f g) by linarith only [o])
    exact (le_sub_iff_add_le.mp (abs_le.mpr ⟨by linarith only [r,j],by linarith only [s,k]⟩))
  · simp only [ite_true] at o ⊢
    linarith only [o,s]

def uncertainty (d : Degree) (a : Box) := a.mass-2*gain d false a.pos a.neg
theorem Has.abs (e : Suitable t.d) (h : Has t l a x) (z : a.bad = 0) (c : a.mass < H) :
    |x| ≤ (uncertainty t.d a:ℝ) := by
  have k := h.sign e z c false
  simp only [Bool.false_eq_true,ite_false] at k
  have b : 2*gain t.d false a.pos a.neg ≤ a.mass := by
    have u : (2:ℝ)*gain t.d false a.pos a.neg ≤ a.mass := by linarith only [k,abs_nonneg x]
    exact_mod_cast u
  rw [uncertainty,Nat.cast_sub b,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [k]

def C : ℕ := 2^138-1
def load (d l : Degree) (p n : ℕ) : Box :=
  let u := p &&& mask d l C
  let v := n &&& mask d l C
  ⟨u,v,total u+total v,0⟩
def read (d l : Degree) (p : ℕ) (i : ℕ) :=
  if d.In l i then blocks d p i &&& C else 0
noncomputable def readValue (t : At) (l : Degree) (p n : ℕ) :=
  val t (read t.d l p)-val t (read t.d l n)

theorem data_bound (s : Suitable t.d) (l : Degree) (p : ℕ) :
    Given t l (p &&& mask t.d l C) (total (p &&& mask t.d l C)) (val t (read t.d l p)) := by
  have hc : C ≤ 2*H := by decide
  have sm : size t.d (read t.d l p) < B-1 := by
    apply size_cap s
    intro i _
    simp only [read]
    split
    · exact Nat.and_le_right.trans hc
    exact Nat.zero_le _
  have w : p &&& mask t.d l C = put t.d (read t.d l p) := clipped s _ _ _ hc
  rw [w,put_total sm]
  refine ⟨_,?_,rfl,rfl,rfl⟩
  intro i _ ne
  by_contra u
  simp [read,u] at ne

theorem load_ok (s : Suitable t.d) (l : Degree) (p n : ℕ) :
    Has t l (load t.d l p n) (readValue t l p n) := by
  intro _
  refine ⟨_,_,_,_,data_bound s l p,data_bound s l n,?_⟩
  simp only [readValue,load,Nat.cast_add]
  constructor <;> linarith

theorem Has.enlarge (h : Has t l a x) {d : ℕ} (z : a.bad = 0)
    (e : |y - x| ≤ (d:ℝ)) :
    Has t l ⟨a.pos,a.neg,a.mass+d,0⟩ y := by
  intro _
  obtain ⟨m,n,p,q,f,g,r,s⟩ := h z
  obtain ⟨o,k⟩ := abs_le.mp e
  refine ⟨_,_,_,_,f,g,?_⟩
  simp only [Nat.cast_add]
  constructor <;> linarith

def err (a b : Box) := (raw a b).add ⟨0,S*S,S*S,0⟩
def accept (d : Degree) (a b : Box) : Box :=
  let r := err a b
  let z := 2*uncertainty d r
  ⟨b.pos,b.neg,b.mass+(z*b.mass/(S*S)+1),r.bad + r.mass/H + z/(S*S)⟩

theorem relative {s e x y w : ℝ} (hs : 0 < s) (h : |s*x*y - s*s| ≤ e)
    (g : |y| ≤ w) (k : 2*e < s*s) :
    |s*x⁻¹-y| *(s*s) ≤ 2*e*w := by
  have ex := abs_le.mp h
  have p : 0 < s*x*y := by linarith only [ex.1,k,mul_pos hs hs]
  have nz : x ≠ 0 := by intro a; rw [a,mul_zero,zero_mul] at p; exact (lt_irrefl _) p
  have eq : (s*x⁻¹-y)*(s*x*y) = -(s*x*y - s*s)*y := by field_simp; ring
  have lower : s*s ≤ 2*(s*x*y) := by linarith only [ex.1,k]
  calc
    _ ≤ |s*x⁻¹-y| *(2*(s*x*y)) := mul_le_mul_of_nonneg_left lower (abs_nonneg _)
    _ = 2*(|s*x*y-s*s| *|y|) := by
      rw [show |s*x⁻¹-y| *(2*(s*x*y)) = 2*|s*x⁻¹-y| *(s*x*y) by ring,mul_assoc]
      have r := congrArg abs eq
      rw [abs_mul,abs_of_pos p,abs_mul,abs_neg] at r
      rw [r]
    _ ≤ _ := by
      rw [mul_assoc 2 e w]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h))
        (by norm_num : (0:ℝ) ≤ 2)

theorem accept_ok (e : Suitable t.d) (h : encloses t a x) (g : Has t t.d b y) :
    encloses t (accept t.d a b) x⁻¹ := by
  intro ok
  let r := err a b
  let q := uncertainty t.d r
  have z : r.bad = 0 ∧ r.mass < H ∧ 2*q < S*S := by
    change r.bad + r.mass/H + 2*q/(S*S) = 0 at ok
    obtain ⟨u,v⟩ := Nat.add_eq_zero_iff.mp ok
    obtain ⟨i,j⟩ := Nat.add_eq_zero_iff.mp u
    exact ⟨i,(Nat.div_eq_zero_iff_lt (by decide : 0 < H)).mp j,
      (Nat.div_eq_zero_iff_lt (Nat.mul_pos scalePos scalePos)).mp v⟩
  have hz : b.bad = 0 := by
    have u : a.bad+b.bad+0=0 := z.1
    omega
  have exact0 : Has t t.d.twice ⟨0,S*S,S*S,0⟩ (-((S:ℝ)*S)) := by
    simpa only [Nat.cast_mul,Box.flip] using (Has.literal t t.d.twice (S*S)).flip
  have d : Has t t.d.twice r ((S:ℝ)*x*y-S*S) := by
    rw [sub_eq_add_neg]
    exact (Has.raw h g).plus exact0
  have er : |(S:ℝ)*x*y-S*S| ≤ (q:ℝ) := Has.abs e d z.1 z.2.1
  have a₁ := relative (by exact_mod_cast scalePos) er (g.limit hz) (by exact_mod_cast z.2.2)
  have a₂ := Box.ceil_le (2*q*b.mass) (Nat.mul_pos scalePos scalePos)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at a₂
  have rj : |(S:ℝ)*x⁻¹-y| ≤ ((2*q*b.mass/(S*S)+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact le_of_mul_le_mul_right (a₁.trans a₂) (show (0:ℝ) < (S:ℝ)*S by exact_mod_cast Nat.mul_pos scalePos scalePos)
  exact g.enlarge hz rj rfl

end EMCProof.Jet
