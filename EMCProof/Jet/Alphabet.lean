module

public import EMCProof.Jet.Evaluate
public import EMCProof.Packed

@[expose] public section

/-!
A finite pattern of additions. Numbering the different summands makes it
possible to check all their multiplicities by one natural number identity.
The base bounds the total number of leaves, independently of their values.
-/
open Finset Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet.Alphabet
open EMCProof.Normal

inductive Tree where
  | item (i : ℕ)
  | pair (p q : Tree)

def base : ℕ := 65536

namespace Tree

def count : Tree → ℕ
  | .item _ => 1
  | .pair p q => count p + count q

def fits (n : ℕ) : Tree → Bool
  | .item i => decide (i < n)
  | .pair p q => fits n p && fits n q

def digits : Tree → ℕ
  | .item i => base^i
  | .pair p q => digits p + digits q

def freq (i : ℕ) : Tree → ℕ
  | .item j => if j = i then 1 else 0
  | .pair p q => freq i p + freq i q

def fill (a : ℕ → Form) : Tree → Form
  | .item i => a i
  | .pair p q => .add (fill a p) (fill a q)

variable {n : ℕ} {x : Tree}
theorem total_count (ok : fits n x = true) : (∑ i ∈ range n, freq i x) = x.count := by
  induction x with
  | item j =>
    have hj : j < n := of_decide_eq_true ok
    simp [freq,count,hj]
  | pair p q l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    simp only [freq,count,sum_add_distrib,l u,r v]

theorem digits_eq (ok : fits n x = true) : x.digits = ∑ i ∈ range n, freq i x * base^i := by
  induction x with
  | item j =>
    have hj : j < n := of_decide_eq_true ok
    simp [freq,digits,ite_mul,hj]
  | pair p q l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    simp only [digits,freq,add_mul,sum_add_distrib,l u,r v]

theorem digit (ok : fits n x = true) (small : x.count < base) (i : ℕ) (hi : i ∈ range n) :
    Packed.digit base i x.digits = freq i x := by
  rw [digits_eq ok,Packed.digit_sum (range n) base i (fun j => freq j x) (fun i => i)
    (by rw [total_count ok];exact small)]
  simp [hi]

end Tree

def repeated (t : Form) : ℕ → ℕ → Form
  | 0, _ => .zero
  | k+1, n =>
    if n = 0 then .zero else
    if n = 1 then t else
    let v := repeated t k (n/2)
    if n%2 = 0 then .add v v else .add t (.add v v)

def sum (a : ℕ → Form) (v : ℕ) : ℕ → Form
  | 0 => .zero
  | i+1 =>
    let t := repeated (a i) 16 (Packed.digit base i v)
    if i = 0 then t else .add t (sum a v i)

structure Reads (f : Form → ℕ) : Prop where
  nil : f .zero = 0
  add : ∀ a b, f (.add a b) = f a + f b

variable {f : Form → ℕ}
theorem Reads.repeat_ok (h : Reads f) (t : Form) (k n : ℕ) (hn : n < 2^k) :
    f (repeated t k n) = n * f t := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    simp [this,repeated,h.nil]
  | succ k ih =>
    rw [repeated]
    split
    · simp_all only [h.nil,zero_mul]
    split
    · rename_i g; rw [g,one_mul]
    rw [pow_succ] at hn
    have v := ih (n/2) (by omega)
    dsimp only
    split
    · rw [h.add,v,← add_mul,show n/2+n/2=n by omega]
    rw [h.add,h.add,v]
    rw [← add_mul,show n/2+n/2=n-1 by omega]
    conv_rhs => rw [show n=1+(n-1) by omega,add_mul,one_mul]

theorem Reads.sum_ok (h : Reads f) (a : ℕ → Form) (v n : ℕ) :
    f (sum a v n) = ∑ i ∈ range n, Packed.digit base i v * f (a i) := by
  induction n with
  | zero => simp [sum,h.nil]
  | succ i ih =>
    have bound : Packed.digit base i v < 2^16 := Nat.mod_lt _ (by decide : 0 < base)
    rw [sum,sum_range_succ]
    split
    · rename_i e
      rw [h.repeat_ok _ _ _ bound]
      simp [e]
    rw [h.add,h.repeat_ok _ _ _ bound,ih,add_comm]

theorem Reads.fill_ok (h : Reads f) (a : ℕ → Form) {n : ℕ} {t : Tree} (p : t.fits n = true) :
    f (t.fill a) = ∑ i ∈ range n, t.freq i * f (a i) := by
  induction t with
  | item i =>
    have hi : i < n := of_decide_eq_true p
    simp [Tree.fill,Tree.freq,ite_mul,hi]
  | pair l r g u =>
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp p
    simp only [Tree.fill,Tree.freq,h.add,g b,u c,add_mul,sum_add_distrib]

theorem Reads.compress (h : Reads f) (a b : ℕ → Form) (eq : ∀ j, f (a j) = f (b j))
    (t : Tree) (n : ℕ) (p : t.fits n = true) (q : t.count < base) :
    f (t.fill a) = f (sum b t.digits n) := by
  rw [h.fill_ok a p,h.sum_ok]
  exact sum_congr rfl fun i hi => by rw [Tree.digit p q i hi,eq]

/-- Values and errors of the two expressions agree for all inputs. -/
def Same (a b : Form) : Prop :=
  ∀ d u v, eval d u v a = eval d u v b

structure Pair where
  source : Form
  target : Form
  same : Same source target

namespace Pair
def leaf (a : Form) : Pair := ⟨a,a,fun _ _ _ => rfl⟩

def add (p q : Pair) : Pair :=
  ⟨.add p.source q.source,.add p.target q.target,
    by intro d u v;rw [eval,eval,p.same,q.same]⟩
def sub (p q : Pair) : Pair :=
  ⟨.sub p.source q.source,.sub p.target q.target,
    by intro d u v;rw [eval,eval,p.same,q.same]⟩
def mul (p q : Pair) : Pair :=
  ⟨.mul p.source q.source,.mul p.target q.target,
    by intro d u v;rw [eval,eval,p.same,q.same]⟩
def div (p q : Pair) : Pair :=
  ⟨.div p.source q.source,.div p.target q.target,
    by intro d u v;rw [eval,eval,p.same,q.same]⟩
def neg (p : Pair) : Pair :=
  ⟨.neg p.source,.neg p.target,by intro d u v;rw [eval,eval,p.same]⟩
def pow (p : Pair) (n : ℕ) : Pair :=
  ⟨.pow p.source n,.pow p.target n,by intro d u v;rw [eval,eval,p.same]⟩

theorem same_box {x y : Box} (a : x.pos = y.pos) (b : x.neg = y.neg)
    (c : x.mass = y.mass) (d : x.bad = y.bad) : x = y := by
  cases x
  cases y
  simp_all

theorem block_eq (a : ℕ → Pair) (t : Tree) (n : ℕ) (p : t.fits n = true) (q : t.count < base) :
    Same (t.fill (fun i => (a i).source)) (sum (fun i => (a i).target) t.digits n) := by
  intro d u v
  have f (g : Box → ℕ) (h : Reads (fun e => g (eval d u v e))) :=
    h.compress (fun i => (a i).source) (fun i => (a i).target)
      (fun i => congrArg g ((a i).same d u v)) t n p q
  have fp := f Box.pos ⟨rfl,fun _ _ => rfl⟩
  have fn := f Box.neg ⟨rfl,fun _ _ => rfl⟩
  have fm := f Box.mass ⟨rfl,fun _ _ => rfl⟩
  have fb := f Box.bad ⟨rfl,fun _ _ => rfl⟩
  exact same_box fp fn fm fb

def block (a : ℕ → Pair) (t : Tree) (n : ℕ) : Pair :=
  ⟨t.fill (fun i => (a i).source),
    if t.fits n && decide (t.count < base) then sum (fun i => (a i).target) t.digits n
    else t.fill (fun i => (a i).source),by
      split
      · rename_i e
        obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
        exact block_eq _ _ _ p (of_decide_eq_true q)
      exact fun _ _ _ => rfl⟩
end Pair
end EMCProof.Jet.Alphabet
