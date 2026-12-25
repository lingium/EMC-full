module

public import EMCProof.Normal.Leading

@[expose] public section

/-! Write a regular expression as c + x*r. Only its divided difference r
is evaluated when the polynomial c vanishes. Every retained divisor is checked. -/
open Erdos1020 Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Normal

def Valid (e : Env) : Form → Prop
  | .add a b | .sub a b | .mul a b => Valid e a ∧ Valid e b
  | .div a b => Valid e a ∧ Valid e b ∧ e.read b ≠ 0
  | .neg a | .pow a (_+1) => Valid e a
  | _ => True

structure Pieces where
  lead : Form
  rest : Form
namespace Pieces
def fixed (a : Form) : Pieces := ⟨a,.zero⟩
def unit : Pieces := ⟨.one,.zero⟩
def neg (p : Pieces) : Pieces := ⟨.neg p.lead,.neg p.rest⟩
def add (p q : Pieces) : Pieces := ⟨.add p.lead q.lead,.add p.rest q.rest⟩
def mul (p q : Pieces) (b : Form) : Pieces :=
  ⟨.mul p.lead q.lead,.add (.mul p.rest b) (.mul p.lead q.rest)⟩
def div (p q : Pieces) (b : Form) : Pieces :=
  ⟨.div p.lead q.lead,
    .div (.sub (.mul p.rest q.lead) (.mul p.lead q.rest)) (.mul b q.lead)⟩
def Is (e : Env) (p : Pieces) (x : ℝ) : Prop :=
  Valid e p.rest → x = e.read p.lead + e.atom .x * e.read p.rest

variable {e : Env} {x y : ℝ} {p q : Pieces}
theorem Is.fixed (e : Env) (a : Form) : Is e (Pieces.fixed a) (e.read a) := by
  intro _
  simp [Pieces.fixed,Env.read,Code.value]
theorem Is.neg (h : Is e p x) : Is e p.neg (-x) := by
  intro t
  change -x = -e.read p.lead + e.atom .x * -e.read p.rest
  rw [h t]; ring
theorem Is.add (h : Is e p x) (k : Is e q y) : Is e (p.add q) (x+y) := by
  intro t
  change Valid e p.rest ∧ Valid e q.rest at t
  change x+y = e.read p.lead + e.read q.lead + e.atom .x * (e.read p.rest + e.read q.rest)
  rw [h t.1,k t.2]; ring
theorem Is.mul (h : Is e p x) {b : Form} (k : Is e q (e.read b)) :
    Is e (p.mul q b) (x*e.read b) := by
  intro t
  change (Valid e p.rest ∧ Valid e b) ∧ (Valid e p.lead ∧ Valid e q.rest) at t
  change x*e.read b = e.read p.lead * e.read q.lead + e.atom .x *
    (e.read p.rest * e.read b + e.read p.lead * e.read q.rest)
  rw [h t.1.1,k t.2.2]
  ring
theorem Is.div (h : Is e p x) {b : Form} (k : Is e q (e.read b)) :
    Is e (p.div q b) (x/e.read b) := by
  intro t
  change ((Valid e p.rest ∧ Valid e q.lead) ∧ (Valid e p.lead ∧ Valid e q.rest)) ∧
    (Valid e b ∧ Valid e q.lead) ∧ e.read b * e.read q.lead ≠ 0 at t
  have nb := left_ne_zero_of_mul t.2.2
  have nl := right_ne_zero_of_mul t.2.2
  change x/e.read b = e.read p.lead / e.read q.lead + e.atom .x *
    ((e.read p.rest * e.read q.lead - e.read p.lead * e.read q.rest) /
      (e.read b * e.read q.lead))
  field_simp
  rw [h t.1.1.1,k t.1.2.2]
  ring
end Pieces

def factor : Scalar → Pieces
  | .name .m | .name .r | .prob _ _ 0 => .unit
  | .name .N => ⟨.one,.sub .one (.atom .y)⟩
  | .name .B => ⟨.arg (.name .b),.atom .gap⟩
  | .name .rho => ⟨.one,.mul (.atom .y) (.arg (.name .rho))⟩
  | .prob .off .here 1 => ⟨.one,.mul (.atom .y) (.arg (.prob .off .here 1))⟩
  | .prob .off .here 2 =>
    ⟨.sub .one (.atom .y),.mul (.mul (.atom .y)
      (.sub (.nat 3) (.mul (.nat 2) (.mul (.atom .x) (.atom .y))))) (.arg (.prob .off .here 2))⟩
  | i => .fixed (.arg i)

def divide : Form → Pieces
  | .atom .x => ⟨.zero,.one⟩
  | .arg i => factor i
  | .neg a => (divide a).neg
  | .add a b => (divide a).add (divide b)
  | .sub a b => (divide a).add (divide b).neg
  | .mul a b => (divide a).mul (divide b) b
  | .div a b => (divide a).div (divide b) b
  | .pow (.atom .x) (n+1) => ⟨.zero,.pow (.atom .x) n⟩
  | a => .fixed a

theorem divide_ok {e : Env} (h : ∀ i, (factor i).Is e (e.arg i)) (a : Form) :
    (divide a).Is e (e.read a) := by
  induction a with
  | atom i =>
    cases i <;> try exact Pieces.Is.fixed _ _
    intro _
    simp [divide,Env.read,Code.value]
  | arg i => exact h i
  | zero | one | nat => exact Pieces.Is.fixed _ _
  | neg _ u => exact u.neg
  | add _ _ u v => exact u.add v
  | sub a b u v =>
    change (divide (a.sub b)).Is e (e.read a - e.read b)
    rw [sub_eq_add_neg]
    exact u.add v.neg
  | mul _ _ u v => exact u.mul v
  | div _ _ u v => exact u.div v
  | pow a n ih =>
    clear ih
    cases a <;> try exact Pieces.Is.fixed _ _
    case atom i =>
      cases i <;> try exact Pieces.Is.fixed _ _
      cases n with
      | zero => exact Pieces.Is.fixed _ _
      | succ =>
        intro _
        simp [divide,Env.read,Code.value,pow_succ']

def finish (a : Part) : Option Form :=
  if 0 ≤ a.x ∧ 0 ≤ a.y then some (a.lower 0 0)
  else if a.x = -1 ∧ a.y = 0 then
    let q := divide a.body
    if Partial.index q.lead = some [] then some q.rest else none
  else none

theorem finished {e : Env} (h : ∀ i, (factor i).Is e (e.arg i)) {a : Part} {b : Form}
    (hp : finish a = some b) (v : Valid e b) : e.read b = a.val e := by
  unfold finish at hp
  dsimp only at hp
  split at hp
  · rename_i le
    cases hp
    simpa only [zpow_zero,one_mul] using Part.lower_val e le.1 le.2
  split at hp
  · rename_i ex
    split at hp
    · rename_i eq
      cases hp
      have k := divide_ok h a.body v
      rw [Partial.clear e eq,zero_add] at k
      rw [Part.val,ex.1,ex.2,zpow_zero,mul_one,zpow_neg,zpow_one,k,inv_mul_cancel_left₀ e.hx]
    contradiction
  contradiction

end EMCProof.Normal
