module

public import EMCProof.Normal.Scale

@[expose] public section

/-! Sparse polynomial test for a vanishing constant coefficient. Unknown
atoms are allowed if multiplied by a polynomial that has already vanished. -/
open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Symbolic (P)
namespace EMCProof.Normal

abbrev Partial := Option P
namespace Partial

def times : Partial → Partial → Partial
  | some [], _ | _, some [] => some []
  | some a, some b => some (P.mul a b)
  | _,_ => none
def plus := Symbolic.combine P.plus
def neg (u : Partial) := u.map P.neg
def inv : Partial → Partial
  | some v => if v = P.literal 1 then some (P.literal 1) else none
  | none => none

def index : Form → Partial
  | .atom .y => some (P.variableAt .r)
  | .arg (.name .b) => some (P.variableAt .b)
  | .atom .gap => some [({g := 1},1)]
  | .zero => some []
  | .one => some (P.literal 1)
  | .nat n => some (P.literal n)
  | .add x y => plus (index x) (index y)
  | .sub x y => plus (index x) (neg (index y))
  | .mul x y => times (index x) (index y)
  | .div x y => times (index x) (inv (index y))
  | .neg x => neg (index x)
  | .pow x n => (index x).map fun u => P.power u n
  | _ => none

noncomputable def sample (e : Env) : Symbolic.Point :=
  ⟨⟨0,e.atom .y,e.arg (.name .b),0,0,0⟩,e.atom .gap⟩
def States (e : Env) (u : Partial) (x : ℝ) := ∀ v, u = some v → P.eval (sample e) v = x

variable {e : Env} {x y : ℝ} {u v : Partial}

theorem States.times (a : States e u x) (b : States e v y) :
    States e (Partial.times u v) (x*y) := by
  intro p h
  unfold Partial.times at h
  split at h
  · cases h
    rw [← a _ rfl,P.eval_nil,zero_mul]
  · cases h
    rw [← b _ rfl,P.eval_nil,mul_zero]
  · cases h
    rw [P.eval_mul,a _ rfl,b _ rfl]
  contradiction

theorem States.plus (a : States e u x) (b : States e v y) :
    States e (Partial.plus u v) (x+y) := by
  intro p h
  obtain ⟨r,i,j⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,k,rfl⟩ := Option.map_eq_some_iff.mp j
  rw [P.eval_plus,a _ i,b _ k]

theorem States.neg (a : States e u x) : States e (Partial.neg u) (-x) := by
  intro p h
  obtain ⟨r,i,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [P.eval_neg,a _ i]

theorem States.inv (a : States e u x) : States e (Partial.inv u) x⁻¹ := by
  intro p h
  unfold Partial.inv at h
  split at h
  · split at h
    · rename_i eq; subst_vars; cases h
      rw [← a _ rfl,P.eval_literal,Nat.cast_one,inv_one]
    contradiction
  contradiction

theorem States.power (a : States e u x) (n : ℕ) :
    States e (u.map fun r => P.power r n) (x^n) := by
  intro p h
  obtain ⟨r,i,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [P.eval_power,a _ i]

theorem correct (e : Env) (f : Form) : States e (index f) (e.read f) := by
  unfold Env.read
  induction f with
  | atom i =>
    cases i <;> simp [States,index,sample,Code.value,Code.Field.atVars,Symbolic.Power.atPoint]
  | arg i =>
    cases i with
    | prob | rank => simp [States,index]
    | name k =>
      cases k <;> simp [States,index,sample,Code.value,Code.Field.atVars]
  | zero | one | nat => simp [States,index,Code.value]
  | add a b u v => exact u.plus v
  | sub a b u v => rw [Code.value,sub_eq_add_neg]; exact u.plus v.neg
  | mul a b u v => exact u.times v
  | div a b u v => rw [Code.value,div_eq_mul_inv]; exact u.times v.inv
  | neg a u => exact u.neg
  | pow a n u => exact u.power n

theorem clear (e : Env) {f : Form} (h : index f = some []) : e.read f = 0 := by
  rw [← correct e f _ h,P.eval_nil]

end Partial
end EMCProof.Normal
