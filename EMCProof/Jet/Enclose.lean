module

public import EMCProof.Jet.Credit
public import EMCProof.Envelope

@[expose] public section

/-! An enclosure is a pair of packed polynomials together with a total mass budget.
The remainder can have either sign. No assumptions are made on its dependence on u,v. -/
namespace EMCProof.Jet
open Finset
def Has (t : At) (l : Degree) (a : Box) (x : ℝ) := a.bad = 0 →
  ∃ m n : ℕ, ∃ p q : ℝ, Given t l a.pos m p ∧ Given t l a.neg n q ∧
    (m:ℝ)+n+p-q ≤ (a.mass:ℝ)+x ∧ (m:ℝ)+n-p+q ≤ (a.mass:ℝ)-x
def raw (a b : Box) : Box :=
  ⟨a.pos*b.pos+a.neg*b.neg,a.pos*b.neg+a.neg*b.pos,a.mass*b.mass,a.bad+b.bad⟩
def round (d : Degree) (a : Box) : Box :=
  ⟨down d a.pos,down d a.neg,a.mass/S+1,a.bad+a.mass/B⟩
def mul (d : Degree) (a b : Box) := round d (raw a b)
def encloses (t : At) (a : Box) (x : ℝ) := Has t t.d a ((S:ℝ)*x)

variable {t : At} {l l' : Degree} {a b : Box} {x y : ℝ}

theorem Has.scale (h : Has t l a x) (j : ℕ) : Has t l (a.scale j) (j*x) := by
  intro z
  obtain ⟨m,n,p,q,f,g,h,k⟩ := h z
  refine ⟨_,_,_,_,f.scale j,g.scale j,?_⟩
  simp only [Box.scale,Nat.cast_mul]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)],
    by linarith only [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) j)]⟩

theorem Has.plus (h : Has t l a x) (k : Has t l b y) : Has t l (a.add b) (x+y) := by
  intro z
  obtain ⟨e,r⟩ := Nat.add_eq_zero_iff.mp z
  obtain ⟨m,n,p,q,f,g,h,u⟩ := h e
  obtain ⟨i,j,w,v,o,d,k,c⟩ := k r
  refine ⟨_,_,_,_,f.plus o,g.plus d,?_⟩
  simp only [Box.add,Nat.cast_add]
  exact ⟨by linarith only [h,k],by linarith only [u,c]⟩

theorem Has.flip (h : Has t l a x) : Has t l a.flip (-x) := by
  intro z
  obtain ⟨m,n,p,q,f,g,h,k⟩ := h z
  exact ⟨_,_,_,_,g,f,by change _ ≤ (a.mass:ℝ)+ -x; linarith,
      by change _ ≤ (a.mass:ℝ)- -x; linarith⟩

theorem Has.literal (t : At) (l : Degree) (n : ℕ) :
    Has t l ⟨n,0,n,0⟩ n := by
  intro _
  exact ⟨_,_,_,_,Given.single t l n,Given.single t l 0,by simp,by simp⟩

theorem Has.widen (h : Has t l a x) (e : ∀ i, t.d.In l i → t.d.In l' i) :
    Has t l' a x := by
  intro z
  obtain ⟨m,n,p,q,f,g,h,k⟩ := h z
  exact ⟨_,_,_,_,f.weaken e,g.weaken e,h,k⟩

theorem Given.nonneg {m n i j : ℕ} {p q : ℝ}
    (f : Given t l m i p) (g : Given t l n j q) :
    0 ≤ (i:ℝ)+j+p-q ∧ 0 ≤ (i:ℝ)+j-p+q := by
  obtain ⟨u,v⟩ := abs_le.mp f.bound
  obtain ⟨o,w⟩ := abs_le.mp g.bound
  constructor <;> linarith

theorem Has.times (h : Has t l a x) (k : Has t l b y)
    (small : ∀ i, t.d.In l i → t.d.In t.d i)
    (endpts : ∀ i j, t.d.In l i → t.d.In l j → t.d.In l' (i+j)) :
    Has t l' (raw a b) (x*y) := by
  intro z
  obtain ⟨e,r⟩ := Nat.add_eq_zero_iff.mp z
  obtain ⟨m,n,p,q,f,g,h,u⟩ := h e
  obtain ⟨i,j,w,v,o,d,k,c⟩ := k r
  refine ⟨_,_,_,_,(f.times o small endpts).plus (g.times d small endpts),
    (f.times d small endpts).plus (g.times o small endpts),?_⟩
  obtain ⟨f1,f2⟩ := f.nonneg g
  obtain ⟨o1,o2⟩ := o.nonneg d
  simp only [raw,Nat.cast_add,Nat.cast_mul]
  constructor
  · linarith only [mul_le_mul h k o1 (f1.trans h),mul_le_mul u c o2 (f2.trans u)]
  · linarith only [mul_le_mul h c o2 (f1.trans h),mul_le_mul u k o1 (f2.trans u)]

theorem Has.raw (h : Has t t.d a x) (k : Has t t.d b y) :
    Has t t.d.twice (Jet.raw a b) (x*y) :=
  h.times k (fun _ e => e) (fun _ _ => Degree.summed)

theorem Has.half (h : Has t t.d.half a x) (k : Has t t.d.half b y) :
    Has t t.d (Jet.raw a b) (x*y) :=
  h.times k (fun _ => Degree.liftHalf) (fun _ _ => Degree.plusHalf)

theorem trim_val (t : At) (f : ℕ → ℕ) :
    let g := trim t.d f
    ((size t.d g:ℝ)+val t g)*S ≤ (size t.d f:ℝ)+val t f ∧
    ((size t.d g:ℝ)-val t g)*S ≤ (size t.d f:ℝ)-val t f := by
  dsimp only [size,val]
  simp only [Nat.cast_sum,← sum_add_distrib,← sum_sub_distrib,sum_mul]
  constructor
  · refine sum_le_sum fun i _ => ?_
    have e : (trim t.d f i:ℝ)*S ≤ f i := by exact_mod_cast trim_le t.d f i
    have a := (abs_le.mp (t.limited i)).1
    linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ 1+t.mono i by linarith)]
  · refine sum_le_sum fun i _ => ?_
    have e : (trim t.d f i:ℝ)*S ≤ f i := by exact_mod_cast trim_le t.d f i
    have a := (abs_le.mp (t.limited i)).2
    linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ 1-t.mono i by linarith)]

theorem down_rep (h : Suitable t.d) (f : ℕ → ℕ) (e : size t.d f < B) :
    Given t t.d (down t.d (put t.d f)) (size t.d (trim t.d f)) (val t (trim t.d f)) := by
  refine ⟨_,?_,down_ok h e,rfl,rfl⟩
  intro i _ ne
  by_contra hx
  simp [trim,hx] at ne

theorem Has.round (h : Suitable t.d) (z : Has t l a ((S:ℝ)*x)) :
    Has t t.d (Jet.round t.d a) x := by
  intro ok
  obtain ⟨i,j⟩ := Nat.add_eq_zero_iff.mp ok
  have bound : a.mass < B := (Nat.div_eq_zero_iff_lt pos).mp j
  obtain ⟨m,n,p,q,v,w,r,s⟩ := z i
  have u : m+n ≤ a.mass := by
    have e : (m:ℝ)+n ≤ a.mass := by linarith only [r,s]
    exact_mod_cast e
  obtain ⟨f,_,eq,rfl,rfl⟩ := v.expansion
  obtain ⟨g,_,eg,rfl,rfl⟩ := w.expansion
  simp only [Jet.round,eq,eg,Nat.cast_add,Nat.cast_one]
  refine ⟨_,_,_,_,down_rep h f (by omega),down_rep h g (by omega),?_⟩
  have hi := Box.ceil_le a.mass scalePos
  have hp : 0 < (S:ℝ) := by exact_mod_cast scalePos
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hi,r,(trim_val t f).1,(trim_val t g).2]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hi,s,(trim_val t f).2,(trim_val t g).1]

theorem encloses.const (t : At) (n : ℕ) : encloses t (Box.exact S n) n := by
  unfold encloses
  simpa only [Nat.cast_mul,Box.exact] using Has.literal t t.d (S*n)
theorem encloses.plus (h : encloses t a x) (k : encloses t b y) :
    encloses t (a.add b) (x+y) := by
  rw [encloses,mul_add]
  exact Has.plus h k
theorem encloses.flip (h : encloses t a x) : encloses t a.flip (-x) := by
  rw [encloses,mul_neg]
  exact Has.flip h
theorem encloses.mul (e : Suitable t.d) (h : encloses t a x) (k : encloses t b y) :
    encloses t (Jet.mul t.d a b) (x*y) := by
  apply Has.round (l := t.d.twice) e
  rw [show (S:ℝ)*(S*(x*y)) = S*x*(S*y) by ring]
  exact Has.raw h k
end EMCProof.Jet
