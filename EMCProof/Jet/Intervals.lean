module

public import EMCProof.Jet.Prices

@[expose] public section

/-!
A closed interval of positive integers [lo,hi]. The right endpoint 0 represents
infinity. The reciprocal coordinate is enclosed at a fixed power-of-two scale.
-/
open Finset Erdos1020.Slice.Parameters
namespace EMCProof.Jet
structure Band where
  lo : ℕ
  hi : ℕ
  deriving Inhabited,DecidableEq,Repr

namespace Band
def contains (b : Band) (n : ℕ) : Prop := b.lo ≤ n ∧ (b.hi = 0 ∨ n ≤ b.hi)
def point (n : ℕ) : Band := ⟨n,n⟩
def all : Band := ⟨24,0⟩
theorem fixed {n k : ℕ} (hn : 0 < n) (h : (point n).contains k) : k = n := by
  simp only [contains,point] at h;omega
theorem unbounded {n : ℕ} (h : 24 ≤ n) : Band.all.contains n := ⟨h,Or.inl rfl⟩

def top (a : Band) := S/a.lo+1
def mid (a : Band) := (S/a.hi+a.top)/2
def radius (a : Band) := a.top - a.mid
def fit (a : Band) (k : ℕ) : Box := ⟨a.mid+a.radius*B^k,0,a.mid+a.radius,0⟩

theorem reaches {a : Band} {n : ℕ} (pos : 1 ≤ a.lo) (h : a.contains n) :
    ∃ u : ℝ, |u| ≤ 1 ∧ S*reciprocal n = (a.mid:ℝ)+a.radius*u := by
  have lt : 0 < (a.lo:ℝ) := by exact_mod_cast pos
  have p : 0 < (n:ℝ) := lt.trans_le (Nat.cast_le.mpr h.1)
  have low : ((S/a.hi:ℕ):ℝ) ≤ S*reciprocal n := by
    rcases h.2 with z|le
    · rw [z,Nat.div_zero,Nat.cast_zero,reciprocal]
      positivity
    have f := Box.floor_le S a.hi
    rw [reciprocal,mul_one_div,le_div_iff₀ p]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (Nat.cast_nonneg _)).trans f
  have hi : S*reciprocal n ≤ (a.top:ℝ) := by
    have g := Box.ceil_le S pos
    rw [top,Nat.cast_add,Nat.cast_one,reciprocal,mul_one_div,div_le_iff₀ p]
    exact g.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.1) (by positivity))
  have nc : 2*a.mid ≤ S/a.hi + a.top := Nat.mul_div_le _ _
  have ne : a.mid ≤ a.top := by
    have c : S/a.hi ≤ a.top := Nat.cast_le.mp (low.trans hi)
    omega
  have a₁ : 2*(a.mid:ℝ) ≤ ((S/a.hi:ℕ):ℝ)+a.top := by exact_mod_cast nc
  have a₂ : (a.radius:ℝ) = (a.top:ℝ)-a.mid := Nat.cast_sub ne
  have e : |S*reciprocal n - (a.mid:ℝ)| ≤ (a.radius:ℝ) :=
    abs_le.mpr ⟨by linarith only [low,a₁,a₂],by linarith only [hi,a₂]⟩
  by_cases z : (a.radius:ℝ) = 0
  · rw [z] at e
    refine ⟨0,by simp,?_⟩
    rw [mul_zero,add_zero]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp e)
  have g := lt_of_le_of_ne (Nat.cast_nonneg (α := ℝ) _) (Ne.symm z)
  refine ⟨(S*reciprocal n - a.mid)/a.radius,?_,?_⟩
  · rw [abs_div,abs_of_pos g,div_le_iff₀ g,one_mul]
    exact e
  rw [mul_div_cancel₀ _ z,add_sub_cancel]

theorem mono (t : At) {i : ℕ} (hi : t.d.In t.d i) (w : ℕ) :
    Given t t.d (w*B^i) w (w*t.mono i) := by
  simpa only [sum_singleton] using push (t := t) (l := t.d) ({i} : Finset ℕ)
    (fun _ => w) (fun _ => i) (fun _ _ _ => ⟨Degree.inside (Degree.liftFull hi),hi⟩)
theorem correct (a : Band) {t : At} {i : ℕ} (hi : t.d.In t.d i) {x : ℝ}
    (e : (S:ℝ)*x = (a.mid:ℝ)+a.radius*t.mono i) :
    encloses t (a.fit i) x := by
  intro _
  refine ⟨_,_,_,_,(Given.single t t.d a.mid).plus (mono t hi a.radius),Given.single t t.d 0,?_⟩
  simp only [fit,Nat.cast_add,Nat.cast_zero,e]
  constructor <;> linarith

theorem x_ok (a : Band) {t : At} (d : 0 < t.d.x) {x : ℝ}
    (e : (S:ℝ)*x = (a.mid:ℝ)+a.radius*t.u) : encloses t (a.fit 1) x := by
  have p : 1 < t.d.pitch := by unfold Degree.pitch;omega
  apply a.correct
  · simp [Degree.In,Nat.div_eq_of_lt p,Nat.mod_eq_of_lt p]; exact d
  · simpa [At.mono,Nat.mod_eq_of_lt p,Nat.div_eq_of_lt p] using e

theorem y_ok (a : Band) {t : At} (d : 0 < t.d.y) {y : ℝ}
    (e : (S:ℝ)*y = (a.mid:ℝ)+a.radius*t.v) :
    encloses t (a.fit t.d.pitch) y := by
  apply a.correct
  · simp [Degree.In,Nat.div_self t.d.pitch_pos]; exact d
  · simpa [At.mono,Nat.div_self t.d.pitch_pos] using e

end Band
theorem stripX {d : Degree} {m r : ℕ} {a : Band} (hd : Suitable d) (u : 0 < d.x)
    (p : 2 ≤ a.lo) (k : 3 ≤ r) (h : a.contains m) :
    ∃ t : At, t.d = d ∧ Prices.Ok t (linesX d r (a.fit 1)) m r := by
  obtain ⟨x,v,e⟩ := Band.reaches (by omega) h
  let t : At := ⟨d,x,0,v,by simp⟩
  exact ⟨t,rfl,linesX_ok (t := t) hd (p.trans h.1) k (a.x_ok u e)⟩

theorem stripY {d : Degree} {m r : ℕ} {a : Band} (hd : Suitable d) (u : 0 < d.y)
    (p : 2 ≤ m) (k : 3 ≤ a.lo) (h : a.contains r) :
    ∃ t : At, t.d = d ∧ Prices.Ok t (linesY d m (a.fit d.pitch)) m r := by
  obtain ⟨y,v,e⟩ := Band.reaches (by omega) h
  let t : At := ⟨d,0,y,by simp,v⟩
  exact ⟨t,rfl,linesY_ok (t := t) hd p (k.trans h.1) (a.y_ok u e)⟩

theorem productBox {d : Degree} {m r : ℕ} {a b : Band} (hd : Suitable d)
    (u : 0 < d.x) (v : 0 < d.y)
    (p : 24 ≤ a.lo) (k : 24 ≤ b.lo) (h : a.contains m) (j : b.contains r) :
    ∃ t : At, t.d = d ∧ Prices.Ok t (both d (a.fit 1) (b.fit d.pitch)) m r := by
  obtain ⟨x,w,e⟩ := Band.reaches (by omega) h
  obtain ⟨y,z,f⟩ := Band.reaches (by omega) j
  let t : At := ⟨d,x,y,w,z⟩
  exact ⟨t,rfl,both_ok (t := t) hd (p.trans h.1) (k.trans j.1) (a.x_ok u e) (b.y_ok v f)⟩

end EMCProof.Jet
