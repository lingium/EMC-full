module

public import EMCProof.Jet.Shift
public import Mathlib.Data.Nat.ModEq

@[expose] public section

open Finset
namespace EMCProof.Jet.Offset

/-- The residue of a sum of nonnegative digit arrays is the sum of their coefficients. -/
def Clean (a : Box) : Prop := a.mass ≡ a.pos + a.neg [MOD B-1]

theorem Clean.zero : Clean ⟨0,0,0,0⟩ := Nat.ModEq.refl _
theorem Clean.load (d l p n) : Clean (Jet.load d l p n) := by
  have e (k : ℕ) : total k ≡ k [MOD B-1] := Nat.mod_mod k _
  exact (e _).add (e _)

variable {a b : Box}
theorem Clean.plus (u : Clean a) (v : Clean b) : Clean (a.add b) := by
  unfold Clean at *
  simp only [Box.add]
  rw [add_add_add_comm]
  exact u.add v

theorem Clean.raw (u : Clean a) (v : Clean b) : Clean (Jet.raw a b) := by
  unfold Clean at *
  refine (u.mul v).trans ?_
  apply congrArg (· % (B-1))
  simp only [Jet.raw]
  ring

theorem Clean.scale (u : Clean a) (n : ℕ) : Clean (a.scale n) := by
  unfold Clean at *
  simp only [Box.scale,← mul_add]
  exact u.mul_left _

theorem maxCode {t : At} {l : Degree} {x m : ℕ} {p : ℝ}
    (h : Given t l x m p) (small : m < B) : x < 2 ^ stride t.d l := by
  obtain ⟨f,hf,rfl,rfl,rfl⟩ := h.expansion
  have e : put t.d f ≤ size t.d f * B^(l.x + t.d.pitch*l.y) := by
    rw [put,size,sum_mul]
    refine sum_le_sum fun i hi => ?_
    by_cases q : f i = 0
    · simp [q]
    have e := hf i hi q
    have a : i ≤ l.x+t.d.pitch*l.y := by
      calc
        i = i%t.d.pitch + t.d.pitch*(i/t.d.pitch) := (Nat.mod_add_div _ _).symm
        _ ≤ _ := Nat.add_le_add e.1 (Nat.mul_le_mul_left _ e.2)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos a)
  have c := e.trans_lt (Nat.mul_lt_mul_of_pos_right small (pow_pos pos _))
  rw [← pow_succ',B,← pow_mul] at c
  rw [stride,show l.x+1+t.d.pitch*l.y=l.x+t.d.pitch*l.y+1 by omega]
  exact c

theorem code_limit {t : At} {x : ℝ} (v : Has t t.d a x) (ok : a.bad = 0) (lm : a.mass < H) :
    a.neg ≤ W t.d ∧ total (a.pos+a.neg) ≤ a.mass := by
  obtain ⟨m,n,p,q,k,j,u,w⟩ := v ok
  have c : m+n ≤ a.mass := by
    have g : (m:ℝ)+n ≤ a.mass := by linarith only [u,w]
    exact_mod_cast g
  have e : m+n < B-1 := (c.trans_lt lm).trans (by decide)
  have r := maxCode j (show n < B by omega)
  constructor
  · exact r.le.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_add_right _ _))
  obtain ⟨f,_,x,y,_⟩ := (k.plus j).expansion
  rw [x,put_total (y ▸ e)]
  exact y ▸ c

structure Regular (d : Degree) (v : Factors Box) : Prop where
  line : ∀ i, Clean (v.free i)
  row : ∀ i j, Clean (v.rows i j)
  shift : ∀ i j, (v.rows i j).neg ≤ R d

theorem decoded {t : At} (fit : Suitable t.d) (u : Payload) : Regular t.d (decode t.d u) := by
  constructor
  · exact fun _ => Clean.load _ _ _ _
  · intro i j
    simp only [decode]
    split
    · exact Clean.zero
    exact Clean.load _ _ _ _
  intro i j
  simp only [decode]
  split
  · exact Nat.zero_le _
  let r := u i >>> (2*j*stride t.d t.d.half)
  have a := data_bound (t := t) fit t.d.half (r >>> stride t.d t.d.half)
  exact (maxCode a ((Nat.mod_lt _ (by decide : 0 < B-1)).trans_le (Nat.sub_le _ _))).le

def entry (d : Degree) (a b : Box) : Box :=
  let x := takePos (R d) a
  let y := takePos (R d) b
  ⟨x*y,x+y,a.mass*b.mass,a.bad+b.bad⟩

def folded (d : Degree) (p : Factors Box) (i j : ℕ) : ℕ → Box
  | 0 => ⟨0,0,0,0⟩
  | n+1 => (folded d p i j n).add (entry d (p.rows i n) (p.rows j n))

def finish (d : Degree) (m n : ℕ) (a : Box) : Box :=
  let z := W d + m*(a.pos + n*(R d * R d)) - (m*R d)*a.neg
  ⟨z,m*a.mass,m*a.mass,a.bad⟩

theorem shift_eq {r : ℕ} (h : a.neg ≤ r) : takePos r a + a.neg = a.pos+r :=
  Nat.sub_add_cancel (by omega)

theorem remove_shift {r p n u v x y : ℕ} (a : x+n=p+r) (b : y+v=u+r) :
    x*y+r*r+(p*v+n*u) = r*(x+y)+(p*u+n*v) := by
  have hx : (x:ℤ)-r = (p:ℤ)-n := by omega
  have hy : (y:ℤ)-r = (u:ℤ)-v := by omega
  have eq := congrArg₂ (·*·) hx hy
  have z : (x:ℤ)*y+r*(r:ℤ)+(p*(v:ℤ)+n*(u:ℤ)) =
      r*((x:ℤ)+y)+(p*(u:ℤ)+n*(v:ℤ)) := by linarith only [eq]
  exact_mod_cast z

variable {d : Degree} {p : Factors Box}
theorem Regular.dot (h : Regular d p) (i j n : ℕ) :
    let a := folded d p i j n
    let b := Jet.dot p i j n
    a.mass = b.mass ∧ a.bad = b.bad ∧ Clean b ∧
      a.pos+n*(R d*R d)+b.neg=R d*a.neg+b.pos := by
  induction n with
  | zero => exact ⟨rfl,rfl,Clean.zero,by simp [folded,Jet.dot]⟩
  | succ n ih =>
    obtain ⟨m,o,b,k⟩ := ih
    dsimp only [folded,Jet.dot]
    refine ⟨congrArg (·+_) m,congrArg (·+_) o,b.plus ((h.row _ _).raw (h.row _ _)),?_⟩
    have eq := remove_shift (shift_eq (h.shift i n)) (shift_eq (h.shift j n))
    simp only [Box.add,entry,raw]
    linarith only [eq,k]

structure Agrees (d : Degree) (a b : Box) : Prop where
  mass : a.mass = b.mass
  bad : a.bad = b.bad
  clean : Clean b
  value : b.neg ≤ W d → a.pos + b.neg = W d + b.pos

theorem Regular.final (h : Regular d p) (i j m n : ℕ) :
    Agrees d (finish d m n (folded d p i j n)) ((Jet.dot p i j n).scale m) := by
  obtain ⟨x,y,z,t⟩ := h.dot i j n
  refine ⟨congrArg (m*·) x,y,z.scale m,?_⟩
  intro e
  simp only [Box.scale,finish] at *
  have q := congrArg (m*·) t
  simp only [mul_add,← mul_assoc] at q ⊢
  omega

def narrow (d : Degree) (v : Factors Box) (i j n m q : ℕ) (rest : Box) :=
  if q < n then choosePrefix (v.zeroTail i q) (finish d m q (folded d v i j q)) rest else rest

def weight (d : Degree) (v : Factors Box) (a : Fast.Slot) :=
  let i := a.left
  let j := a.right
  let n := a.dim
  let m := a.mult
  if n = 0 then
    let q := v.free i
    (⟨takePos (W d) q,q.mass,q.mass,q.bad⟩ : Box)
  else
    narrow d v i j n m 2 <| narrow d v i j n m 5 <|
    narrow d v i j n m 8 <| narrow d v i j n m 12 <|
    narrow d v i j n m 16 (finish d m n (folded d v i j n))

theorem Regular.narrow (h : Regular d p) {x y : Box} (i j n m q : ℕ)
    (ok : Agrees d x (y.scale m)) :
    Agrees d (Offset.narrow d p i j n m q x) ((shorten p i j n q y).scale m) := by
  unfold Offset.narrow shorten choosePrefix
  split
  · split
    · exact h.final _ _ _ _
    exact ok
  exact ok

theorem Regular.slot (h : Regular d p) (a : Fast.Slot) :
    Agrees d (weight d p a) (squareSlot p a) := by
  unfold weight squareSlot
  dsimp only
  split
  · refine ⟨rfl,rfl,h.line _,?_⟩
    intro e
    exact (shift_eq e).trans (Nat.add_comm _ _)
  exact h.narrow _ _ _ _ 2 <| h.narrow _ _ _ _ 5 <| h.narrow _ _ _ _ 8 <|
    h.narrow _ _ _ _ 12 <| h.narrow _ _ _ _ 16 (h.final _ _ _ _)
end EMCProof.Jet.Offset
