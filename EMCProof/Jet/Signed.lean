module

public import EMCProof.Jet.Account
public import EMCProof.Jet.Weights

@[expose] public section

/-! Compute the final linear combination with the same offset on both factors.
The size can be carried separately, since every monomial has value 1 modulo B−1. -/
open Erdos1020 Erdos1020.Domains Erdos1020.Symbolic
open Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet.Offset
open EMCProof.Normal

structure Values where
  product : ℕ
  linear : ℕ
  full : ℕ
  size : ℕ
  bad : ℕ

def Values.plus (a b : Values) : Values :=
  ⟨a.product+b.product,a.linear+b.linear,a.full+b.full,a.size+b.size,a.bad+b.bad⟩

def pay (d : Degree) (a b : Box) : Values :=
  let z := takePos (W d) b
  ⟨a.pos*z,a.pos+z,a.mass*b.mass,a.mass*total (b.pos+b.neg),
    a.bad + (b.bad + (b.mass/H + a.mass/H))⟩

noncomputable def sum (d : Degree) (u : Atom → Box) (v : Scalar → Box) (p : Factors Box) :
    Sparse.Positions → Values
  | [] => ⟨0,0,0,0,0⟩
  | (i,q)::xs => (pay d (weight d p (Fast.refs i)) (scalar d u v q)).plus (sum d u v p xs)

def charge (d : Degree) (w : Word) (b n : ℕ) (a : Values) : Box.Cost :=
  let c := credit d w.isEmpty n a.product a.linear a.size
  if w.isEmpty then ⟨a.full,c,a.bad+a.full/H⟩
  else ⟨b*a.full,b*c,a.bad+a.full/H⟩

noncomputable def account (d : Degree) (u : Atom → Box) (v : Scalar → Box) (p : Factors Box) :
    List Sparse.Receipt → Sparse.Columns → Box.Cost
  | (w,b)::a,(_,l)::xs => (charge d w b l.length (sum d u v p l)).plus (account d u v p a xs)
  | _,_ => ⟨0,0,0⟩

structure AgreesAt (d : Degree) (n : ℕ) (a : Values) (b : Box) : Prop where
  valid : b.bad = 0
  amount : a.full = b.mass
  limit : a.size ≤ b.mass
  residue : a.size ≡ b.pos+b.neg [MOD B-1]
  value : a.product + n*(W d*W d) + b.neg = W d*a.linear + b.pos

variable {t : At} {u : Atom → Box} {v : Scalar → Box}
  {s k : ℕ} {z : Region} {hs : 2 ≤ s} {hk : 3 ≤ k}
  {p : Factors Box} {r : Factors ℝ} {f : Key → ℝ}

theorem single {x y a : Box} {m n : ℝ} (e : Agrees t.d a x)
    (h : Has t t.d x m) (g : Has t t.d y n)
    (ok : (pay t.d a y).bad = 0) :
    AgreesAt t.d 1 (pay t.d a y) (raw x y) := by
  simp only [pay,Nat.add_eq_zero_iff] at ok
  obtain ⟨i,j,l,w⟩ := ok
  have nn : 0 < H := by decide
  have b := (Nat.div_eq_zero_iff_lt nn).mp w
  have c := (Nat.div_eq_zero_iff_lt nn).mp l
  rw [e.bad] at i
  rw [e.mass] at b
  have a1 := (code_limit h i b).1
  obtain ⟨a2,b2⟩ := code_limit g j c
  constructor
  · simp [raw,i,j]
  · simp [pay,raw,e.mass]
  · simpa only [pay,raw,e.mass] using Nat.mul_le_mul_left x.mass b2
  · have rt : total (y.pos+y.neg) ≡ y.pos+y.neg [MOD B-1] := Nat.mod_mod _ _
    have rm : x.mass ≡ x.pos+x.neg [MOD B-1] := e.clean
    simp only [pay,raw,e.mass]
    refine (rm.mul rt).trans ?_
    apply congrArg (· % (B-1))
    ring
  · simpa only [pay,raw,one_mul] using
      (remove_shift ((e.value a1).trans (Nat.add_comm _ _)) (shift_eq a2))

theorem all_terms (h : InputOk t u v (env s k z hs hk)) (g : Encoded t p r)
    (q : Regular t.d p) (l : Sparse.Positions) (ok : (sum t.d u v p l).bad = 0) :
    AgreesAt t.d l.length (sum t.d u v p l) (column t.d u v p l) := by
  induction l with
  | nil => exact ⟨rfl,rfl,le_rfl,Nat.ModEq.refl _,by simp [sum,column]⟩
  | cons a l ih =>
    rcases a with ⟨i,y⟩
    simp only [sum,Values.plus,Nat.add_eq_zero_iff] at ok
    have j := ih ok.2
    have m := single (q.slot (Fast.refs i)) (g.slot _) (scalar_ok h y) ok.1
    simp only [sum,column,List.length_cons]
    constructor
    · exact Nat.add_eq_zero_iff.mpr ⟨m.valid,j.valid⟩
    · exact congrArg₂ (·+·) m.amount j.amount
    · exact Nat.add_le_add m.limit j.limit
    · simp only [Box.add,Values.plus]
      rw [add_add_add_comm _ _ _ _]
      exact m.residue.add j.residue
    · simp only [Values.plus,Box.add]
      linarith only [m.value,j.value]

theorem credit_eq {a : Values} {b : Box} {x : ℝ} {n : ℕ} (fit : Suitable t.d)
    (e : AgreesAt t.d n a b) (h : Has t t.d.twice b x) (limit : a.full < H)
    (known : Bool) :
    credit t.d known n a.product a.linear a.size = gain t.d known b.pos b.neg := by
  rw [e.amount] at limit
  obtain ⟨m,o,p,q,g,l,r,s⟩ := h e.valid
  have u : m+o ≤ b.mass := by
    have w : (m:ℝ)+o ≤ b.mass := by linarith only [r,s]
    exact_mod_cast w
  have small := (u.trans_lt limit).trans (by decide : H < B-1)
  have j : a.size = m+o := by
    have v : a.size%(B-1) = total (b.pos+b.neg) := e.residue
    obtain ⟨f,_,x,y,_⟩ := (g.plus l).expansion
    rw [Nat.mod_eq_of_lt (e.limit.trans_lt (limit.trans (by decide))),x,
      put_total (y ▸ small),← y] at v
    exact v
  have eq : pad t.d H+a.product+n*(W t.d*W t.d) - W t.d*a.linear =
      pad t.d H + b.pos - b.neg := by
    have := e.value
    omega
  unfold credit
  rw [j,eq]
  obtain ⟨f,_,x1,y1,_⟩ := g.expansion
  obtain ⟨G,_,x2,y2,_⟩ := l.expansion
  rw [x1,x2,y1,y2]
  exact measure_eq fit (by omega) (by omega) known

theorem charged (h : InputOk t u v (env s k z hs hk)) (g : Encoded t p r)
    (q : Regular t.d p) (w : Word) (b : ℕ) (l : Sparse.Positions)
    (ok : (charge t.d w b l.length (sum t.d u v p l)).bad = 0) :
    charge t.d w b l.length (sum t.d u v p l) =
      Jet.charge t.d w b (column t.d u v p l) := by
  unfold charge at ok ⊢
  unfold Jet.charge
  dsimp only at ok ⊢
  split at ok
  · rename_i he
    obtain ⟨i,j⟩ := Nat.add_eq_zero_iff.mp ok
    have a := all_terms h g q l i
    have z := credit_eq h.fit a (column_ok h g _) ((Nat.div_eq_zero_iff_lt (by decide : 0 < H)).mp j) true
    simp only [he,ite_true,z,i,a.valid,a.amount]
  · rename_i he
    obtain ⟨i,j⟩ := Nat.add_eq_zero_iff.mp ok
    have a := all_terms h g q l i
    have z := credit_eq h.fit a (column_ok h g _) ((Nat.div_eq_zero_iff_lt (by decide : 0 < H)).mp j) false
    have hf : w.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hf,Bool.false_eq_true,ite_false,z,i,a.valid,a.amount]

theorem equal (h : InputOk t u v (env s k z hs hk)) (g : Encoded t p r)
    (q : Regular t.d p) (x : List Sparse.Receipt) (y : Sparse.Columns)
    (ok : (account t.d u v p x y).bad = 0) :
    account t.d u v p x y = Jet.account t.d u v p x y := by
  induction x generalizing y with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      obtain ⟨w,k⟩ := a
      obtain ⟨_,l⟩ := b
      simp only [account,Box.Cost.plus,Nat.add_eq_zero_iff] at ok
      rw [account,Jet.account,charged h g q _ _ _ ok.1,ih _ ok.2]

theorem sound (h : InputOk t u v (env s k z hs hk)) (g : Encoded t p r)
    (q : Regular t.d p) {x : List Sparse.Receipt} {y : Sparse.Columns}
    (ok : (account t.d u v p x y).passes = true) :
    (Jet.account t.d u v p x y).passes = true := by
  rw [← equal h g q x y (eq_of_beq (Bool.and_eq_true_iff.mp ok).1)]
  exact ok

end EMCProof.Jet.Offset
