module

public import Std
public import Vendor.Erdos1020General.CodeReflexive
public import Vendor.Erdos1020General.CodeArray

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/SymbolOrder.lean -/
section FileSymbolOrder
/-! A structurally recursive merge and sort. The permutation proof does not depend on the comparison. -/

namespace Erdos1020.Symbolic
variable {α : Type}

namespace Sequence

def interleave (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, x::l, y::r =>
    if le x y then x :: interleave le n l (y::r)
    else y :: interleave le n (x::l) r

def merge (l r : List α) (le : α → α → Bool) :=
  interleave le (l.length+r.length) l r

def order (le : α → α → Bool) : Nat → List α → List α
  | 0, l => l
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x::y::l =>
    let p := (x::y::l).splitAt ((l.length+3)/2)
    merge (order le n p.1) (order le n p.2) le

def sort (l : List α) (le : α → α → Bool) := order le l.length l

theorem interleave_perm (le : α → α → Bool) (n : Nat) (l r : List α) :
    (interleave le n l r).Perm (l ++ r) := by
  induction n generalizing l r with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons x l =>
      cases r with
      | nil => simp [interleave]
      | cons y r =>
        rw [interleave]
        split
        · exact List.Perm.cons _ (ih _ _)
        exact (List.Perm.cons y (ih (x::l) r)).trans List.perm_middle.symm

theorem merge_perm (le : α → α → Bool) {l r : List α} :
    (merge l r le).Perm (l ++ r) := interleave_perm _ _ _ _

theorem order_perm (le : α → α → Bool) (n : Nat) (l : List α) :
    (order le n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    match l with
    | [] => exact List.Perm.refl _
    | [_] => exact List.Perm.refl _
    | x::y::l =>
      rw [order]
      apply (merge_perm le).trans
      apply ((ih _).append (ih _)).trans
      simp [List.splitAt_eq]

theorem sort_perm (l : List α) (le : α → α → Bool) : (sort l le).Perm l :=
  order_perm _ _ _

theorem repeated : sort [3,0,9,2,2,1,7] (fun i j => decide (i ≤ j)) = [0,1,2,2,3,7,9] := by
  decide +kernel

end Sequence

end Erdos1020.Symbolic
end FileSymbolOrder

/- Erdos1020General/SymbolSparse.lean -/
section FileSymbolSparse
/-! The executable part of the sparse polynomial operations. -/

namespace Erdos1020.Symbolic
variable {K α β : Type}

abbrev Terms (K α : Type) := List (K × α)

structure AddRules (K α : Type) where
  le : K → K → Bool
  add : α → α → α
  zero : α → Bool

structure Rules (K α : Type) extends AddRules K α where
  join : K → K → K
  times : α → α → α
  opposite : α → α

namespace AddRules
variable [DecidableEq K] (a : AddRules K α)

def put (i : K) (x : α) (t : Terms K α) :=
  if a.zero x then t else (i,x)::t

def collect (x : K × α) : Terms K α → Terms K α
  | [] => a.put x.1 x.2 []
  | y::t => if x.1 = y.1 then a.put x.1 (a.add x.2 y.2) t
            else a.put x.1 x.2 (y::t)

def squeeze (l : Terms K α) := l.foldr a.collect []

def sum (l t : Terms K α) : Terms K α :=
  if l.isEmpty then t else if t.isEmpty then l else
    a.squeeze (Sequence.merge l t fun x y => a.le x.1 y.1)

end AddRules

namespace Rules
variable [DecidableEq K] (a : Rules K α)

def timesEach (x : K × α) (t : Terms K α) : Terms K α :=
  t.map fun y => (a.join x.1 y.1, a.times x.2 y.2)

def product (l t : Terms K α) : Terms K α :=
  a.squeeze (Sequence.sort (l.flatMap fun x => a.timesEach x t) fun x y => a.le x.1 y.1)

def minus (l : Terms K α) : Terms K α := l.map fun x => (x.1,a.opposite x.2)

end Rules

structure Power where
  m : Nat := 0
  r : Nat := 0
  b : Nat := 0
  B : Nat := 0
  bt : Nat := 0
  Bt : Nat := 0
  g : Nat := 0
  deriving DecidableEq, Repr, BEq

abbrev P := Terms Power Int

namespace Power

/-- This number is a sorting hint. Equality is always checked on all seven fields. -/
def index (d : Power) :=
  (((((d.m*256+d.r)*256+d.b)*256+d.B)*256+d.bt)*256+d.Bt)*256+d.g

def join (x y : Power) : Power :=
  ⟨x.m+y.m,x.r+y.r,x.b+y.b,x.B+y.B,x.bt+y.bt,x.Bt+y.Bt,x.g+y.g⟩

def minus (x y : Power) : Power :=
  ⟨x.m-y.m,x.r-y.r,x.b-y.b,x.B-y.B,x.bt-y.bt,x.Bt-y.Bt,x.g-y.g⟩

end Power

namespace P
def rules : Rules Power Int where
  le x y := decide (x.index ≥ y.index)
  add x y := x+y
  zero x := decide (x=0)
  join := Power.join
  times x y := x*y
  opposite x := -x

def literal (n : Nat) : P := if n = 0 then [] else [({},n)]
def plus (p q : P) := rules.sum p q
def neg (p : P) := rules.minus p
def mul (p q : P) : P :=
  if p = literal 1 then q else if q = literal 1 then p else rules.product p q

def power (p : P) : Nat → P
  | 0 => literal 1
  | n+1 => mul p (power p n)

/-- Division may add a short polynomial to a long remainder many times.
Stop the merge at the first unmodified suffix. -/
def quick : Nat → P → P → P
  | _, t, [] => t
  | _, [], y => y
  | 0, t, u => plus t u
  | n+1, (a,u)::l, (b,v)::r =>
    if a = b then rules.put a (u+v) (quick n l r)
    else if a.index > b.index then (a,u)::quick n l ((b,v)::r)
    else (b,v)::quick n ((a,u)::l) r

/-- Long division only suggests an answer. Fuel, ordering and guesses
do not enter the proof of correctness. -/
def trial (q : P) (j : Power) (y : Int) : Nat → P → P → Option P
  | _, [], acc => some acc.reverse
  | 0, _::_, _ => none
  | fuel+1, (i,x)::t, acc =>
    let k := i.minus j
    let a := x / y
    if a = 0 ∨ k.join j ≠ i ∨ a*y ≠ x then none else
    let b := rules.timesEach (k,-a) q
    trial q j y fuel (quick 256 t b) ((k,a)::acc)

def guess (p q : P) : Option P :=
  match q with
  | [] => none
  | (j,y)::t => trial t j y (p.length*2 + 20) p []

def quotient (p q : P) : Option P :=
  match guess p q with
  | none => none
  | some a => if mul a q = p then some a else none

end P

end Erdos1020.Symbolic
end FileSymbolSparse

/- Erdos1020General/SymbolData.lean -/
section FileSymbolData
/-! Executable fractions and moment words. Inversion is restricted to a supplied table. -/

namespace Erdos1020.Symbolic
variable {K α β : Type}

/-- Each denominator is a list of positions in a fixed table. Every
entry of the table must be nonzero, including entries canceled later. -/
abbrev Bank := Array P

def entry (D : Bank) (i : Nat) := D[i]?.getD (P.literal 1)

def byFactors (D : Bank) (p : P) : List Nat → P
  | [] => p
  | i::t => byFactors D (P.mul p (entry D i)) t

/-- Factored denominator indices can repeat. -/
structure Frac where
  num : P
  ds : List Nat
  deriving DecidableEq, BEq, Repr

namespace Frac

def reduce (D : Bank) (p : P) : List Nat → Frac
  | [] => ⟨p,[]⟩
  | i::t =>
    if p.isEmpty then ⟨[],[]⟩ else
    match P.quotient p (entry D i) with
    | some a => reduce D a t
    | none =>
      let a := reduce D p t
      ⟨a.num,i::a.ds⟩

def make (D : Bank) (p : P) (t : List Nat) : Frac :=
  let a := reduce D p t
  ⟨a.num, Sequence.sort a.ds (fun i j => decide (i≤j))⟩

def separate : List Nat → List Nat → List Nat × List Nat
  | [], e => (e,[])
  | i::d, e =>
    if i ∈ e then separate d (e.erase i)
    else let v := separate d e; (v.1, i::v.2)

def numOnly (p : P) : Frac := ⟨p,[]⟩
def nat (n : Nat) := numOnly (P.literal n)
def neg (a : Frac) : Frac := ⟨P.neg a.num,a.ds⟩
def mul (D : Bank) (a b : Frac) : Frac :=
  make D (P.mul a.num b.num) (a.ds ++ b.ds)
def add (D : Bank) (a b : Frac) : Frac :=
  if a.num.isEmpty then b else if b.num.isEmpty then a else
  if a.ds = b.ds then make D (P.plus a.num b.num) a.ds else
    let x := separate a.ds b.ds
    make D (P.plus (byFactors D a.num x.1) (byFactors D b.num x.2)) (a.ds ++ x.1)

def inverse (D : Bank) (a : Frac) : Option Frac :=
  let i := D.findIdx (fun q => decide (q = a.num))
  if entry D i = a.num then some (make D (byFactors D (P.literal 1) a.ds) [i])
  else none

end Frac

abbrev Word := List Nat
abbrev Form := Terms Word Frac

def sorted (w : Word) := Sequence.sort w (fun i j => decide (i≤j))

namespace Form

def rules (D : Bank) : Rules Word Frac where
  le x y := decide (x ≤ y)
  add := Frac.add D
  zero x := x.num.isEmpty
  join x y := sorted (x++y)
  times := Frac.mul D
  opposite := Frac.neg

def fixed (x : Frac) : Form := if x.num.isEmpty then [] else [([],x)]
def atom (w : Word) : Form := [(w,Frac.nat 1)]
def plus (D : Bank) (l t : Form) := (rules D).sum l t
def prod (D : Bank) (l t : Form) := (rules D).product l t
def neg (D : Bank) (l : Form) := (rules D).minus l
def power (D : Bank) (l : Form) : Nat → Form
  | 0 => fixed (Frac.nat 1)
  | j+1 => prod D (power D l j) l

def inverse (D : Bank) : Form → Option Form
  | [([],c)] => (Frac.inverse D c).map fixed
  | _ => none

end Form

def combine (f : α → α → β) (a b : Option α) : Option β :=
  a.bind fun x => b.map (f x)

abbrev Input := Option Form

def tag (n : Nat) : Input := some (Form.fixed (Frac.nat n))

end Erdos1020.Symbolic
end FileSymbolData

/- Erdos1020General/CodeParameters.lean -/
section FileCodeParameters
/-! Literal six-variable formulas used by the numerical evaluator. -/

namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains

inductive Field where
  | m | r | b | B | bt | Bt
  deriving DecidableEq, Repr

noncomputable def Field.atVars (s : Wire.Vars) : Field → ℝ
  | .m => s.m
  | .r => s.r
  | .b => s.b
  | .B => s.B
  | .bt => s.bt
  | .Bt => s.Bt

def p0 : Term Field := (.sub (.mul (.add (.atom .m) .one) (.atom .r)) .one)
def p1 : Term Field := (.div (.sub p0 .one) (.sub p0 (.atom .r)))
def p2 : Term Field := (.div (.sub (.atom .r) .one) (.sub (.sub p0 (.atom .r)) .one))
def p3 : Term Field := (.div (.sub (.atom .r) (.nat 2)) (.sub (.sub p0 (.atom .r)) (.nat 2)))
def p4 : Term Field := (.div (.mul (.atom .b) (.sub (.atom .r) .one)) (.add (.sub (.atom .r) .one) (.atom .b)))
def p5 : Term Field := (.div (.mul (.atom .r) (.atom .b)) (.add (.sub (.atom .r) .one) (.atom .b)))
def p6 : Term Field := (.div (.mul (.atom .B) (.sub (.atom .r) .one)) (.add (.sub (.atom .r) .one) (.atom .B)))
def p7 : Term Field := (.div (.mul (.atom .r) (.atom .B)) (.add (.sub (.atom .r) .one) (.atom .B)))
def p8 : Term Field := (.mul (.atom .bt) (.sub (.sub (.atom .r) .one) .one))
def p9 : Term Field := (.add (.sub (.sub (.atom .r) .one) .one) (.atom .bt))
def p10 : Term Field := (.div (.mul (.sub (.atom .r) .one) (.atom .bt)) p9)
def p11 : Term Field := (.mul (.atom .Bt) (.sub (.sub (.atom .r) .one) .one))
def p12 : Term Field := (.add (.sub (.sub (.atom .r) .one) .one) (.atom .Bt))
def p13 : Term Field := (.div (.mul (.sub (.atom .r) .one) (.atom .Bt)) p12)
def p14 : Term Field := (.mul (.div p8 p9) (.sub (.atom .r) .one))
def p15 : Term Field := (.mul (.atom .m) (.sub (.atom .r) (.nat 2)))
def p16 : Term Field := (.div (.mul p10 (.sub (.atom .r) (.nat 2))) (.add p15 .one))
def p17 : Term Field := (.add (.mul (.atom .m) (.sub (.atom .r) .one)) .one)
def p18 : Term Field := (.div (.mul (.atom .m) (.sub (.atom .r) .one)) p17)
def p19 : Term Field := (.mul (.div .one (.atom .m)) (.sub .one (.div .one (.atom .r))))
def p20 : Term Field := (.sub (.add .one p19) (.div .one (.atom .m)))
def p21 : Term Field := (.mul (.div .one (.atom .m)) (.div .one (.atom .r)))
def p22 : Term Field := (.mul (.add .one p19) (.sub (.add .one p19) p21))
def p23 : Term Field := (.mul (.mul (.atom .B) (.div .one (.atom .r))) p5)
def p24 : Term Field := (.sub (.add p4 p23) (.mul p23 (.add .one p19)))
def p25 : Term Field := (.mul (.div (.sub (.add .one p19) p21) p20) p24)
def p26 : Term Field := (.mul (.div p20 p22) (.pow (.div p25 (.atom .b)) 2))
def p27 : Term Field := (.mul (.add .one (.div .one (.atom .m))) (.sub .one (.div .one (.atom .r))))
def p28 : Term Field := (.add .one (.div (.div .one (.atom .r)) p27))
def p29 : Term Field := (.mul (.div (.nat 17) (.nat 20)) (.mul p26 p28))
def p30 : Term Field := (.sub .one (.add (.sub p5 p4) (.div .one (.nat 10))))
def p31 : Term Field := (.sub (.atom .B) (.mul (.sub (.atom .B) (.atom .b)) p30))
def p32 : Term Field := (.mul (.mul p1 (.atom .B)) (.div .one (.atom .r)))
def p33 : Term Field := (.mul (.sub .one (.atom .b)) (.sub .one (.sub p5 p4)))
def p34 : Term Field := (.div p0 (.add (.sub p0 (.atom .r)) .one))
def p35 : Term Field := (.div (.mul (.mul p32 (.sub .one p33)) p34) (.atom .b))
def p36 : Term Field := (.sub (.div (.mul p1 p31) (.atom .b)) p35)
def p37 : Term Field := (.add (.sub .one (.atom .B)) (.mul (.atom .B) (.div .one (.atom .r))))
def p38 : Term Field := (.mul (.mul p37 (.sub .one (.atom .b))) p34)
def p39 : Term Field := (.mul (.sub (.sub (.atom .B) (.atom .b)) p38) p30)
def p40 : Term Field := (.mul p1 (.add (.sub .one (.atom .B)) p39))
def p41 : Term Field := (.add (.mul (.sub .one (.atom .b)) (.atom .b)) (.pow (.sub (.atom .B) (.atom .b)) 2))
def p42 : Term Field := (.div (.mul p41 (.sub .one (.sub p5 p4))) (.mul (.atom .b) (.atom .b)))
def p43 : Term Field := (.mul (.div (.nat 11) (.nat 10)) (.mul p26 p28))
def p44 : Term Field := (.add (.sub p5 p4) (.div (.nat 3) (.nat 10)))
def p45 : Term Field := (.mul (.sub (.atom .B) (.atom .b)) (.sub .one p44))
def p46 : Term Field := (.div (.mul p1 (.sub (.atom .B) p45)) (.atom .b))
def p47 : Term Field := (.sub .one (.mul (.sub .one (.atom .b)) p30))
def p48 : Term Field := (.div (.mul (.mul p32 p47) p34) (.atom .b))
def p49 : Term Field := (.mul (.sub (.sub (.atom .B) (.atom .b)) p38) (.sub .one p44))
def p50 : Term Field := (.mul p1 (.add (.sub .one (.atom .B)) p49))
def p51 : Term Field := (.div (.mul p41 p30) (.mul (.atom .b) (.atom .b)))
def p52 : Term Field := (.mul (.sub (.atom .B) (.atom .b)) (.sub .one (.div (.nat 61) (.nat 100))))
def p53 : Term Field := (.div (.mul p1 (.sub (.atom .B) p52)) (.atom .b))
def p54 : Term Field := (.mul (.sub .one (.atom .b)) (.sub .one p44))
def p55 : Term Field := (.div (.mul (.mul p32 (.sub .one p54)) p34) (.atom .b))
def p56 : Term Field := (.mul (.sub (.sub (.atom .B) (.atom .b)) p38) (.sub .one (.div (.nat 61) (.nat 100))))
def p57 : Term Field := (.mul p1 (.add (.sub .one (.atom .B)) p56))
def p58 : Term Field := (.div (.mul p41 (.sub .one p44)) (.mul (.atom .b) (.atom .b)))
def p59 : Term Field := (.div .one (.mul (.nat 2) (.add (.atom .m) .one)))

def parameter (a : Wire.Area) (z : Region) : Wire.Key → Term Field
  | .m => (.atom .m)
  | .r => (.atom .r)
  | .N => p0
  | .b => (.atom .b)
  | .B => (.atom .B)
  | .bt => (.atom .bt)
  | .Bt => (.atom .Bt)
  | .rho => (.div (.atom .r) (.sub p0 (.atom .r)))
  | .fac => p1
  | .lo => p2
  | .hi => (.mul p2 p3)
  | .D => p4
  | .E => p5
  | .Dm => p6
  | .Fm => p7
  | .dk => (.div p8 p9)
  | .fk => p10
  | .dm => (.div p11 p12)
  | .fm => p13
  | .newUpper => (.add (.div p8 p9) (.div p14 p15))
  | .newLower => (.add p10 p16)
  | .T1 => (.mul p18 p5)
  | .eStar => (.sub p5 p4)
  | .eLo => match z with
    | .low | .high | .small | .medium | .large => (.sub p5 p4)
    | .middle => (.add (.sub p5 p4) (.div .one (.nat 10)))
    | .far => p44
  | .eHi => match z with
    | .low | .high | .small | .medium | .large => (.add (.sub p5 p4) (.div .one (.nat 10)))
    | .middle => p44
    | .far => (.div (.nat 61) (.nat 100))
  | .vLo => match a,z with
    | .four,.low | .four,.middle | .four,.far | .grid,.low | .grid,.middle | .grid,.far | .x,.low | .x,.middle | .x,.far | .y,.low | .y,.middle | .y,.far | .corner,.middle | .corner,.far => (.div .one (.nat 1000))
    | .four,.high | .grid,.high | .x,.high | .y,.high | .corner,.high => p43
    | .four,.small | .four,.medium | .four,.large | .grid,.small | .grid,.medium | .grid,.large | .x,.small | .x,.medium | .x,.large | .y,.small | .y,.medium | .y,.large | .corner,.small | .corner,.medium | .corner,.large => p29
    | .corner,.low => (.div .one (.nat 16))
  | .vHi => match z with
    | .low => p29
    | .high | .middle | .far => (.div (.nat 9) (.nat 4))
    | .small | .medium | .large => p43
  | .Cu => match z with
    | .low | .high | .small | .medium | .large => p36
    | .middle => (.sub p46 p48)
    | .far => (.sub p53 p55)
  | .Ju => match z with
    | .low | .high | .small | .medium | .large => (.div p40 (.atom .b))
    | .middle => (.div p50 (.atom .b))
    | .far => (.div p57 (.atom .b))
  | .Vmax => match z with
    | .low | .high | .small | .medium | .large => p42
    | .middle => p51
    | .far => p58
  | .baseRate => match z with
    | .low | .high | .middle | .far | .small => (.div (.nat 3) (.nat 100))
    | .medium => (.div (.nat 7) (.nat 50))
    | .large => if a.wide then (.div (.nat 13) (.nat 50)) else (.div (.nat 21) (.nat 100))
  | .highRate => match z with
    | .low | .high | .middle | .far | .large => .one
    | .small => if a.wide then (.div (.nat 7) (.nat 50)) else (.div (.nat 21) (.nat 100))
    | .medium => (.div (.nat 13) (.nat 50))
  | .piMin => match a with
    | .four => (.div .one (.nat 25))
    | .grid | .x | .y | .corner => p59
  | .awayMin => match a with
    | .four => (.div .one (.nat 30))
    | .grid | .x => (.div .one (.nat 25))
    | .y | .corner => (.div .one (.nat 20))
  | .amplitude => match a with
    | .four => .one
    | .grid | .x | .y | .corner => (.div (.nat 3) (.nat 4))

noncomputable def interpret (s : Wire.Vars) := value (fun _ => 0) (Field.atVars s)

set_option maxHeartbeats 6000000 in
theorem parameter_ok (s : Wire.Vars) (a : Wire.Area) (z : Region) (k : Wire.Key) :
    interpret s (parameter a z k) = Wire.numeric s a z k := by
  cases k with
  | m => code_refl
  | r => code_refl
  | N => code_refl
  | b => code_refl
  | B => code_refl
  | bt => code_refl
  | Bt => code_refl
  | rho => code_refl
  | fac => code_refl
  | lo => code_refl
  | hi => code_refl
  | D => code_refl
  | E => code_refl
  | Dm => code_refl
  | Fm => code_refl
  | dk => code_refl
  | fk => code_refl
  | dm => code_refl
  | fm => code_refl
  | newUpper => code_refl
  | newLower => code_refl
  | T1 => code_refl
  | eStar => code_refl
  | eLo => cases z <;> code_refl
  | eHi => cases z <;> code_refl
  | vLo => cases a <;> cases z <;> code_refl
  | vHi => cases z <;> code_refl
  | Cu => cases z <;> code_refl
  | Ju => cases z <;> code_refl
  | Vmax => cases z <;> code_refl
  | baseRate => cases a <;> cases z <;> code_refl
  | highRate => cases a <;> cases z <;> code_refl
  | piMin => cases a <;> code_refl
  | awayMin => cases a <;> code_refl
  | amplitude => cases a <;> code_refl

end Erdos1020.Slice.Traces.Moments.Code
end FileCodeParameters

/- Erdos1020General/CodeVariables.lean -/
section FileCodeVariables
/-! Include ranks and all three populations in the six-variable program. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

def ground : Term Field := .sub (.mul (.add (.atom .m) .one) (.atom .r)) .one

def sampleSize : Wire.Pop → Term Field
  | .all => ground
  | .off => .sub ground (.atom .r)
  | .tail => .sub ground (.atom .m)

def rankSize (t : Site) : Term Field := .sub (.atom .r) (.nat t.index)

def factorial (a : Term Field) : ℕ → Term Field
  | 0 => .one
  | n+1 => .mul (.sub a (.nat n)) (factorial a n)

def formula (a : Wire.Area) (z : Region) : Scalar → Term Field
  | .name k => parameter a z k
  | .rank j => rankSize j
  | .prob p j d => .div (factorial (rankSize j) d) (factorial (sampleSize p) d)

theorem sampleSize_eq (s : Wire.Vars) (p : Wire.Pop) :
    interpret s (sampleSize p) = p.count s := by cases p <;> code_refl

theorem factorial_eq (s : Wire.Vars) (t : Term Field) (n : ℕ) :
    interpret s (factorial t n) = Wire.falling (interpret s t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorial,Wire.falling,← ih]
    rfl

theorem formula_eq (s : Wire.Vars) (a : Wire.Area) (z : Region) (t : Scalar) :
    interpret s (formula a z t) = numeric s a z t := by
  cases t with
  | name k => exact parameter_ok s a z k
  | rank j => rfl
  | prob p j d =>
    change interpret s (factorial (rankSize j) d) / interpret s (factorial (sampleSize p) d)
       = Wire.falling (s.r - j.index) d / Wire.falling (p.count s) d
    rw [factorial_eq,factorial_eq,sampleSize_eq]
    rfl

theorem exact_symbol (p : Wire.Space n m r) (z : Region) (t : Scalar) :
    interpret (Wire.fromInputs (exactInputs m r)) (formula (Wire.area m r) z t) =
      original n m r z t := by
  rw [Wire.source_eq,formula_eq,scalars p]

end Erdos1020.Slice.Traces.Moments.Code
end
end FileCodeVariables

/- Erdos1020General/TapeCore.lean -/
section FileTapeCore
/-! A shared arithmetic circuit with an interpretation as the original literal syntax. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
open Erdos1020.Domains Parameters
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

/-- Primitive inputs are the six-variable scalars and named moments.
Internal references point into previously computed lists. -/
inductive Address where
  | input (slot : ℕ)
  | ref (a b : ℕ)
  deriving Repr, DecidableEq

abbrev Step := Term Address
abbrev Script := List (List Step)
abbrev Store (α : Type) := List (List α)

structure Ops (α : Type) where
  input : ℕ → α
  arg : Scalar → α
  zero : α
  one : α
  nat : ℕ → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  neg : α → α
  pow : α → ℕ → α

def fold (a : Ops α) (v : K → α) : Term K → α
  | .atom x => v x
  | .arg s => a.arg s
  | .zero => a.zero
  | .one => a.one
  | .nat n => a.nat n
  | .add x y => a.add (fold a v x) (fold a v y)
  | .sub x y => a.sub (fold a v x) (fold a v y)
  | .mul x y => a.mul (fold a v x) (fold a v y)
  | .div x y => a.div (fold a v x) (fold a v y)
  | .neg x => a.neg (fold a v x)
  | .pow x n => a.pow (fold a v x) n

def read (a : Ops α) (e : Store α) : Address → α
  | .input i => a.input i
  | .ref i j => ((e[i]?.getD [])[j]?).getD a.zero

def run (a : Ops α) (e : Store α) (steps : List Step) :=
  steps.map (fold a (read a e))

def build (a : Ops α) : Script → Store α
  | [] => []
  | l::t =>
    let e := build a t
    run a e l :: e

/-- Only singleton columns will be used. The definition is total even if
a proposed index is not in the list. -/
def keyAt (i : ℕ) : Key := (standard.col i).head?.getD .v

def syntaxOps : Ops (Term Key) where
  input i := .atom (keyAt i)
  arg := .arg
  zero := .zero
  one := .one
  nat := .nat
  add := .add
  sub := .sub
  mul := .mul
  div := .div
  neg := .neg
  pow := .pow

def unroll (t : Term Entry) := fold syntaxOps Entry.expr t

theorem unroll_eq (s : Wire.Vars) (a : Wire.Area) (z : Region)
    (f : Key → ℝ) (t : Term Entry) :
    value (numeric s a z) f (unroll t) = Code.run s a z f t := by
  induction t <;> simp only [unroll,Code.run,fold,syntaxOps,value,Entry.atPoint] at * <;>
    simp_all

theorem missing (a : Ops α) (i j : ℕ) : read a [] (.ref i j) = a.zero := by
  simp [read]

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeCore

/- Erdos1020General/TapeLaw.lean -/
section FileTapeLaw
/-! Correctness of evaluation with shared intermediate expressions. -/

namespace Erdos1020.Slice.Traces.Moments.Code.Tape
open Erdos1020.Domains Parameters
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

/-- A numerical operation may return a whole enclosure.
The relation records what the computed element controls. -/
structure Sound (A : Ops α) (R : α → ℝ → Prop)
    (s : Scalar → ℝ) (f : Key → ℝ) : Prop where
  input (i : ℕ) : R (A.input i) (f (keyAt i))
  arg (i : Scalar) : R (A.arg i) (s i)
  zero : R A.zero 0
  one : R A.one 1
  nat (n : ℕ) : R (A.nat n) n
  add {u v x y} : R u x → R v y → R (A.add u v) (x+y)
  sub {u v x y} : R u x → R v y → R (A.sub u v) (x-y)
  mul {u v x y} : R u x → R v y → R (A.mul u v) (x*y)
  div {u v x y} : R u x → R v y → R (A.div u v) (x/y)
  neg {u x} : R u x → R (A.neg u) (-x)
  pow {u x} (d : ℕ) : R u x → R (A.pow u d) (x^d)

variable {A : Ops α} {R : α → ℝ → Prop} {s : Scalar → ℝ} {f : Key → ℝ}

/-- Positions beyond the end of the list are assigned the stated default. -/
theorem readAt {a : α} {b : β} {l : List α} {t : List β} {P : α → β → Prop}
    (h : List.Forall₂ P l t) (e : P a b) (i : ℕ) :
    P (l[i]?.getD a) (t[i]?.getD b) := by
  induction h generalizing i with
  | nil => simpa using e
  | cons g _ ih =>
    cases i with
    | zero => exact g
    | succ i => exact ih i

theorem maps {P : α → β → Prop} {u : K → α} {v : K → β}
    (h : ∀ i, P (u i) (v i)) (l : List K) :
    List.Forall₂ P (l.map u) (l.map v) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => exact .cons (h i) ih

namespace Sound

variable (h : Sound A R s f)
include h

theorem single {u : K → α} {v : K → ℝ}
    (w : ∀ i, R (u i) (v i)) (t : Term K) :
    R (fold A u t) (value s v t) := by
  induction t with
  | atom i => exact w i
  | arg i => exact h.arg i
  | zero => exact h.zero
  | one => exact h.one
  | nat n => exact h.nat n
  | add _ _ p q => exact h.add p q
  | sub _ _ p q => exact h.sub p q
  | mul _ _ p q => exact h.mul p q
  | div _ _ p q => exact h.div p q
  | neg _ p => exact h.neg p
  | pow _ n p => exact h.pow n p

theorem pair {u : K → α} {v : K → Term Key}
    (w : ∀ i, R (u i) (value s f (v i))) (t : Term K) :
    R (fold A u t) (value s f (fold syntaxOps v t)) := by
  induction t with
  | atom i => exact w i
  | arg i => exact h.arg i
  | zero => exact h.zero
  | one => exact h.one
  | nat n => exact h.nat n
  | add _ _ p q => exact h.add p q
  | sub _ _ p q => exact h.sub p q
  | mul _ _ p q => exact h.mul p q
  | div _ _ p q => exact h.div p q
  | neg _ p => exact h.neg p
  | pow _ n p => exact h.pow n p

theorem step {u : Store α} {v : Store (Term Key)}
    (w : List.Forall₂ (List.Forall₂ fun x y => R x (value s f y)) u v)
    (l : List Step) :
    List.Forall₂ (fun x y => R x (value s f y)) (run A u l) (run syntaxOps v l) := by
  apply maps
  intro i
  apply h.pair
  intro a
  cases a with
  | input i => exact h.input i
  | ref i j => exact readAt (readAt w .nil i) (show R A.zero (value s f .zero) from h.zero) j

theorem all (t : Script) :
    List.Forall₂ (List.Forall₂ fun x y => R x (value s f y)) (build A t)
      (build syntaxOps t) := by
  induction t with
  | nil => exact .nil
  | cons l t ih => exact .cons (h.step ih l) ih

end Sound

theorem compiled {a : Wire.Area} {v : Wire.Vars} {l : List Step} {t : Script}
    {xs : List (Term Entry)} (h : Sound A R (numeric v a z) f)
    (ok : run syntaxOps (build syntaxOps t) l = xs.map unroll) :
    List.Forall₂ R (run A (build A t) l) (xs.map (Code.run v a z f)) := by
  have g := h.step (h.all t) l
  rw [ok] at g
  have tr : ∀ (u : List α) (w : List (Term Key)),
      List.Forall₂ (fun x y => R x (value (numeric v a z) f y)) u w →
      List.Forall₂ R u (w.map (value (numeric v a z) f)) := by
    intro u w hw
    induction hw with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih
  have p := tr _ _ g
  simpa only [List.map_map,Function.comp_def,unroll_eq] using p

end Erdos1020.Slice.Traces.Moments.Code.Tape
end FileTapeLaw

/- Erdos1020General/SymbolList.lean -/
section FileSymbolList
/-! Combine sparse polynomial terms without assuming any property of the sorting order. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

noncomputable def val (f : K → ℝ) (g : α → ℝ) (l : Terms K α) :=
  (l.map fun o => f o.1 * g o.2).sum

variable {f : K → ℝ} {g : α → ℝ}
@[simp] theorem val_nil (f : K → ℝ) (g : α → ℝ) : val f g [] = 0 := by simp [val]
@[simp] theorem val_cons (f : K → ℝ) (g : α → ℝ) (k : K) (a : α) (l : Terms K α) :
    val f g ((k,a)::l) = f k * g a + val f g l := by simp [val]

theorem val_append (f : K → ℝ) (g : α → ℝ) (l t : Terms K α) :
    val f g (l ++ t) = val f g l + val f g t := by simp [val]

theorem val_perm {l t : Terms K α} (h : l.Perm t) : val f g l = val f g t :=
  (h.map _).sum_eq

namespace AddRules
variable [DecidableEq K] (a : AddRules K α)

structure Correct (g : α → ℝ) : Prop where
  add (u v : α) : g (a.add u v) = g u + g v
  zero (u : α) : a.zero u = true → g u = 0

variable {a} (h : a.Correct g)
include h

omit [DecidableEq K] in
theorem Correct.put (f : K → ℝ) (i : K) (x : α) (t : Terms K α) :
    val f g (a.put i x t) = f i * g x + val f g t := by
  unfold AddRules.put
  split
  · rename_i e; rw [h.zero _ e,mul_zero,zero_add]
  rfl

theorem Correct.collect (f : K → ℝ) (x : K × α) (l : Terms K α) :
    val f g (a.collect x l) = f x.1 * g x.2 + val f g l := by
  rcases x with ⟨i,u⟩
  cases l with
  | nil => exact h.put f i u []
  | cons y l =>
    rcases y with ⟨j,v⟩
    simp only [AddRules.collect]
    split
    · rename_i e; subst j
      rw [h.put,h.add,val_cons,mul_add,add_assoc]
    exact h.put f _ _ _

theorem Correct.squeeze (f : K → ℝ) (l : Terms K α) :
    val f g (a.squeeze l) = val f g l := by
  unfold AddRules.squeeze
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons,h.collect,ih]
    exact (val_cons _ _ _ _ _).symm

theorem Correct.sum (f : K → ℝ) (l t : Terms K α) :
    val f g (a.sum l t) = val f g l + val f g t := by
  unfold AddRules.sum
  split
  · rename_i e; simp at e; simp [e]
  split
  · rename_i e; simp at e; simp [e]
  rw [h.squeeze,val_perm (Sequence.merge_perm _),val_append]

end AddRules

namespace Rules
variable [DecidableEq K] (a : Rules K α)

structure Correct (f : K → ℝ) (g : α → ℝ) : Prop extends a.toAddRules.Correct g where
  join (i j : K) : f (a.join i j) = f i * f j
  times (u v : α) : g (a.times u v) = g u * g v
  opposite (u : α) : g (a.opposite u) = -g u

variable {a} (h : a.Correct f g)
include h

omit [DecidableEq K] in
theorem Correct.timesEach (x : K × α) (t : Terms K α) :
    val f g (a.timesEach x t) = (f x.1 * g x.2) * val f g t := by
  induction t with
  | nil => simp [Rules.timesEach]
  | cons y t ih =>
    rcases y with ⟨j,y⟩
    simp only [Rules.timesEach,List.map_cons,val_cons,h.join,h.times] at *
    rw [ih]
    ring

theorem Correct.product (l t : Terms K α) :
    val f g (a.product l t) = val f g l * val f g t := by
  unfold Rules.product
  rw [h.toCorrect.squeeze,val_perm (Sequence.sort_perm _ _)]
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,val_append,h.timesEach,ih,← add_mul,← val_cons]

omit [DecidableEq K] in
theorem Correct.minus (l : Terms K α) :
    val f g (a.minus l) = -val f g l := by
  induction l with
  | nil => simp [Rules.minus]
  | cons x l ih =>
    rcases x with ⟨i,w⟩
    simp only [Rules.minus,List.map_cons,val_cons,h.opposite] at *
    rw [ih]
    ring

end Rules

end Erdos1020.Symbolic
end FileSymbolList

/- Erdos1020General/SymbolPowers.lean -/
section FileSymbolPowers
/-! Sparse integer polynomials in the six parameters and the optional difference quotient. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

structure Point extends Wire.Vars where
  g : ℝ

namespace Power

def coordinate : Code.Field → Power
  | .m => {m := 1}
  | .r => {r := 1}
  | .b => {b := 1}
  | .B => {B := 1}
  | .bt => {bt := 1}
  | .Bt => {Bt := 1}

noncomputable def atPoint (s : Point) (d : Power) :=
  s.m^d.m * s.r^d.r * s.b^d.b * s.B^d.B * s.bt^d.bt * s.Bt^d.Bt * s.g^d.g

theorem at_join (s : Point) (x y : Power) :
    atPoint s (x.join y) = atPoint s x * atPoint s y := by
  simp only [atPoint,join,pow_add]
  ring

theorem at_coordinate (s : Point) (i : Code.Field) :
    atPoint s (coordinate i) = i.atVars s.toVars := by
  cases i <;> simp [atPoint,coordinate,Code.Field.atVars]

end Power

namespace P

def variableAt (i : Code.Field) : P := [(Power.coordinate i,1)]
noncomputable def eval (s : Point) (p : P) := val (Power.atPoint s) (fun v : ℤ => (v : ℝ)) p

variable (s : Point) (p q : P)

theorem correct : rules.Correct (Power.atPoint s) (fun v : ℤ => (v : ℝ)) where
  add := by simp [rules]
  zero := by simp [rules]
  join := Power.at_join s
  times := by simp [rules]
  opposite := by simp [rules]

@[simp] theorem eval_nil : eval s [] = 0 := val_nil _ _
@[simp] theorem eval_literal (n : ℕ) : eval s (literal n) = n := by
  unfold literal
  split
  · subst n; simp
  simp [eval,Power.atPoint]

@[simp] theorem eval_atom (x : Power) (v : ℤ) :
    eval s [(x,v)] = x.atPoint s * (v : ℝ) := by simp [eval]

@[simp] theorem eval_variableAt (i : Code.Field) :
    eval s (variableAt i) = i.atVars s.toVars := by
  simp [variableAt,Power.at_coordinate]

@[simp] theorem eval_plus : eval s (plus p q) = eval s p + eval s q :=
  (correct s).toCorrect.sum _ p q

@[simp] theorem eval_neg : eval s (neg p) = -eval s p := (correct s).minus p

@[simp] theorem eval_mul : eval s (mul p q) = eval s p * eval s q := by
  unfold mul
  split
  · subst p; simp
  split
  · subst q; simp
  exact (correct s).product p q

@[simp] theorem eval_power (n : ℕ) : eval s (power p n) = (eval s p)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,eval_mul,ih,pow_succ']

end P

end Erdos1020.Symbolic
end FileSymbolPowers

/- Erdos1020General/SymbolDivide.lean -/
section FileSymbolDivide
/-! Check each proposed polynomial cancellation by exact multiplication. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

namespace P

theorem quotient_ok {p q a : P} (h : quotient p q = some a) (s : Point) :
    eval s a * eval s q = eval s p := by
  unfold quotient at h
  split at h
  · contradiction
  split at h
  · rename_i e; cases h; rw [← eval_mul,e]
  contradiction

end P

def Stable (D : Bank) (s : Point) := ∀ j, P.eval s (entry D j) ≠ 0

noncomputable def den (s : Point) (D : Bank) (l : List ℕ) :=
  (l.map fun i => P.eval s (entry D i)).prod

variable {s : Point} {D : Bank}

@[simp] theorem den_nil (s : Point) (D : Bank) : den s D [] = 1 := by simp [den]

@[simp] theorem den_cons (s : Point) (D : Bank) (i : ℕ) (l : List ℕ) :
    den s D (i::l) = P.eval s (entry D i) * den s D l := by simp [den]

@[simp] theorem den_append (s : Point) (D : Bank) (l t : List ℕ) :
    den s D (l++t) = den s D l * den s D t := by simp [den]

theorem den_perm {l t : List ℕ} (h : l.Perm t) : den s D l = den s D t :=
  (h.map _).prod_eq

theorem Stable.nz (h : Stable D s) (l : List ℕ) : den s D l ≠ 0 := by
  induction l with
  | nil => simp
  | cons i l ih => rw [den_cons]; exact mul_ne_zero (h _) ih

@[simp] theorem eval_factors (s : Point) (D : Bank) (p : P) (l : List ℕ) :
    P.eval s (byFactors D p l) = P.eval s p * den s D l := by
  induction l generalizing p with
  | nil => simp [byFactors]
  | cons i l ih => rw [byFactors,ih,P.eval_mul,den_cons,mul_assoc]

end Erdos1020.Symbolic
end FileSymbolDivide

/- Erdos1020General/SymbolCancel.lean -/
section FileSymbolCancel
/-! Normalize fractions and align the two denominators of a sum. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

namespace Frac
variable {D : Bank} {s : Point}

noncomputable def eval (s : Point) (D : Bank) (a : Frac) :=
  P.eval s a.num / den s D a.ds

theorem eval_reduce (h : Stable D s) (p : P) (t : List ℕ) :
    eval s D (reduce D p t) = P.eval s p / den s D t := by
  induction t generalizing p with
  | nil => rfl
  | cons i t ih =>
    rw [reduce,den_cons]
    split
    · rename_i e; simp at e; simp [e,eval]
    split
    · rename_i a ha
      rw [ih,← P.quotient_ok ha s]
      field_simp [h i,h.nz t]
    · change P.eval s (reduce D p t).num / den s D (i::(reduce D p t).ds) = _
      rw [den_cons,mul_comm,← div_div]
      have a := ih p
      unfold eval at a
      rw [a,div_div,mul_comm]

theorem eval_make (h : Stable D s) (p : P) (t : List ℕ) :
    eval s D (make D p t) = P.eval s p / den s D t := by
  unfold make eval
  dsimp only
  rw [den_perm (Sequence.sort_perm _ _)]
  exact eval_reduce h p t

theorem separate_ok (s : Point) (D : Bank) (d e : List ℕ) :
    den s D d * den s D (separate d e).1 =
      den s D e * den s D (separate d e).2 := by
  induction d generalizing e with
  | nil => simp [separate]
  | cons i d ih =>
    rw [separate,den_cons]
    split
    · rename_i hi
      rw [mul_assoc,ih,den_perm (List.perm_cons_erase hi),den_cons,mul_assoc]
    · dsimp only
      rw [den_cons,mul_assoc,ih]
      ring

end Frac

end Erdos1020.Symbolic
end FileSymbolCancel

/- Erdos1020General/SymbolFraction.lean -/
section FileSymbolFraction
/-! Exact field arithmetic with explicit rejection of unknown divisors. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

namespace Frac
variable {s : Point} {D : Bank}

@[simp] theorem eval_numOnly (s : Point) (D : Bank) (p : P) :
    eval s D (numOnly p) = P.eval s p := by simp [eval,numOnly]

@[simp] theorem eval_nat (s : Point) (D : Bank) (n : ℕ) :
    eval s D (nat n) = n := by simp [nat]

@[simp] theorem eval_neg (s : Point) (D : Bank) (a : Frac) :
    eval s D (neg a) = -eval s D a := by simp [eval,neg,neg_div]

theorem eval_mul (h : Stable D s) (a b : Frac) :
    eval s D (mul D a b) = eval s D a * eval s D b := by
  rw [mul,eval_make h,P.eval_mul,den_append,← div_mul_div_comm]
  rfl

theorem eval_add (h : Stable D s) (a b : Frac) :
    eval s D (add D a b) = eval s D a + eval s D b := by
  unfold add
  split
  · rename_i e; simp at e; simp [eval,e]
  split
  · rename_i e; simp at e; simp [eval,e]
  split
  · rename_i e; rw [eval_make h,P.eval_plus,add_div]; simp [eval,e]
  dsimp only
  rw [eval_make h,P.eval_plus,eval_factors,eval_factors,den_append,add_div,
    mul_div_mul_right _ _ (h.nz _),separate_ok,mul_div_mul_right _ _ (h.nz _)]
  rfl

theorem eval_inverse (h : Stable D s) {a b : Frac} (e : inverse D a = some b) :
    eval s D b = (eval s D a)⁻¹ := by
  unfold inverse at e
  dsimp only at e
  split at e
  · rename_i eq; cases e
    rw [eval_make h,eval_factors,den_cons,eq,P.eval_literal,den_nil,mul_one,
      Nat.cast_one,one_mul,eval,inv_div]
  contradiction

theorem eval_zero {a : Frac} (e : a.num.isEmpty = true) : eval s D a = 0 := by
  simp at e
  simp [eval,e]

end Frac

end Erdos1020.Symbolic
end FileSymbolFraction

/- Erdos1020General/SymbolGates.lean -/
section FileSymbolGates
/-! A fixed table of sixty strictly positive polynomial divisors. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

/-- A polynomial which is strictly positive on the whole parameter range.
This includes the endpoint m = 2, r = 3. -/
structure Gate where
  p : P
  pos : ∀ s : Point, Wire.Safe s.toVars → 0 < P.eval s p

namespace Gate

def num (n : ℕ) (h : 0 < n := by decide) : Gate where
  p := P.literal n
  pos s _ := by rw [P.eval_literal]; exact_mod_cast h

def var (i : Code.Field) : Gate where
  p := P.variableAt i
  pos s h := by
    rw [P.eval_variableAt]
    cases i
    · exact lt_of_lt_of_le (by norm_num) h.hm
    · exact lt_of_lt_of_le (by norm_num) h.hr
    · exact h.b.1
    · exact h.B.1
    · exact h.bt.1
    exact h.Bt.1

def add (x y : Gate) : Gate where
  p := P.plus x.p y.p
  pos s h := by rw [P.eval_plus]; exact add_pos (x.pos s h) (y.pos s h)

def mul (x y : Gate) : Gate where
  p := P.mul x.p y.p
  pos s h := by rw [P.eval_mul]; exact mul_pos (x.pos s h) (y.pos s h)

def diff (x y : Gate) (p : ∀ s : Point, Wire.Safe s.toVars →
    P.eval s y.p < P.eval s x.p) : Gate where
  p := P.plus x.p (P.neg y.p)
  pos s h := by rw [P.eval_plus,P.eval_neg,← sub_eq_add_neg]; exact sub_pos.mpr (p s h)

def one := num 1
def two := num 2
def a := var .m
def t := var .r
def b := var .b
def B := var .B
def bt := var .bt
def Bt := var .Bt
def u := a.mul t
def up := a.add one
def mb := one.diff b (by intro s h; simpa [one,num,b,var,Code.Field.atVars] using h.b.2)
def mB := one.diff B (by intro s h; simpa [one,num,B,var,Code.Field.atVars] using h.B.2)
def mbt := one.diff bt (by intro s h; simpa [one,num,bt,var,Code.Field.atVars] using h.bt.2)
def mBt := one.diff Bt (by intro s h; simpa [one,num,Bt,var,Code.Field.atVars] using h.Bt.2)

def am := a.diff one (by
  intro s h; simp [a,one,num,var,Code.Field.atVars]; linarith [h.hm])
def tm := t.diff one (by
  intro s h; simp [t,one,num,var,Code.Field.atVars]; linarith [h.hr])
def tj := t.diff two (by
  intro s h; simp [t,two,num,var,Code.Field.atVars]; linarith [h.hr])

theorem mr (s : Point) (h : Wire.Safe s.toVars) : 6 ≤ s.m*s.r := by
  nlinarith [h.hm,h.hr]

def productCut (i : ℕ) (hi : 0 < i := by decide) (hi' : i ≤ 5 := by decide) : Gate :=
  u.diff (num i hi) (by
    intro s h; simp [u,mul,a,t,num,var,Code.Field.atVars]
    have w : (i : ℝ) ≤ 5 := by exact_mod_cast hi'
    linarith [mr s h])

def fullCut (i : ℕ) (hi : 0 < i := by decide) (hi' : i ≤ 8 := by decide) : Gate :=
  (up.mul t).diff (num i hi) (by
    intro s h; simp [up,add,one,mul,a,t,num,var,Code.Field.atVars]
    have w : (i : ℝ) ≤ 8 := by exact_mod_cast hi'
    linarith [mr s h,h.hr])

def tailCut (i : ℕ) (hi : 0 < i := by decide) (hi' : i ≤ 4 := by decide) : Gate :=
  ((a.mul tm).add t).diff (num i hi) (by
    intro s h; simp [tm,diff,add,one,mul,a,t,num,var,Code.Field.atVars]
    have w : (i : ℝ) ≤ 4 := by exact_mod_cast hi'
    nlinarith [h.hm,h.hr])

/-- The order helps align equal factors. The sign proof uses membership alone. -/
def choices : List Gate := [
  fullCut 8, fullCut 7, fullCut 6, fullCut 5, tailCut 4, fullCut 4, productCut 4,
  tailCut 3, fullCut 3, productCut 3, tj.add Bt, tj.add bt, tj.mul mbt,
  tj, tailCut 2, fullCut 2, productCut 2, tm.add B, tm.add b, tm, tailCut 1,
  fullCut 1, am, productCut 1, mBt, mB.mul mB, mB, mb, one.add (a.mul tj),
  one.add (a.mul tm), two, (fullCut 1).mul (fullCut 2), two.mul up,
  num 3, num 4, num 7, num 10, num 13, num 16, num 20, num 25, num 30,
  num 50, num 100, num 125, num 400, num 1000, bt, b, b.mul up, b.mul b,
  t.mul (productCut 1), t, t.mul b, a.mul tj, a.mul tm, a, u.mul (productCut 1), u,
  ((u.mul tm).mul up).mul (productCut 1)]

def bank : Bank := (choices.map Gate.p).toArray

theorem stable {s : Point} (h : Wire.Safe s.toVars) : Stable bank s := by
  intro j
  simp only [entry,bank,List.getElem?_toArray,List.getElem?_map]
  cases choices[j]? with
  | none => simp
  | some a => exact (a.pos s h).ne'

end Gate

end Erdos1020.Symbolic
end FileSymbolGates

/- Erdos1020General/SymbolWords.lean -/
section FileSymbolWords
/-! Collect moment words and their rational coefficients, with partial scalar inversion. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

noncomputable def evalWord (f : Key → ℝ) (w : Word) :=
  (w.map (fun i => f (Tape.keyAt i))).prod

theorem eval_sorted (f : Key → ℝ) (w : Word) :
    evalWord f (sorted w) = evalWord f w :=
  ((Sequence.sort_perm _ _).map _).prod_eq

namespace Form

noncomputable def eval (s : Point) (D : Bank) (f : Key → ℝ) :=
  val (evalWord f) (Frac.eval s D)

variable {s : Point} {D : Bank} (f : Key → ℝ)

theorem correct (h : Stable D s) : (rules D).Correct (evalWord f) (Frac.eval s D) where
  add := Frac.eval_add h
  zero _ := Frac.eval_zero
  join i j := by
    change evalWord f (sorted (i++j)) = _
    rw [eval_sorted]
    simp [evalWord]
  times := Frac.eval_mul h
  opposite := Frac.eval_neg s D

@[simp] theorem eval_fixed (s : Point) (D : Bank) (x : Frac) :
    eval s D f (fixed x) = Frac.eval s D x := by
  unfold fixed
  split
  · rename_i e; rw [Frac.eval_zero e]; exact val_nil _ _
  rw [eval,val_cons,val_nil]
  simp [evalWord]

@[simp] theorem eval_atom (s : Point) (D : Bank) (w : Word) :
    eval s D f (atom w) = evalWord f w := by simp [atom,eval]

theorem eval_plus (h : Stable D s) (l t : Form) :
    eval s D f (plus D l t) = eval s D f l + eval s D f t :=
  (correct f h).toCorrect.sum _ l t

theorem eval_neg (h : Stable D s) (l : Form) :
    eval s D f (neg D l) = -eval s D f l := (correct f h).minus l

theorem eval_prod (h : Stable D s) (l t : Form) :
    eval s D f (prod D l t) = eval s D f l * eval s D f t :=
  (correct f h).product l t

theorem eval_power (h : Stable D s) (l : Form) (n : ℕ) :
    eval s D f (power D l n) = (eval s D f l)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,eval_prod f h,ih,pow_succ]

theorem eval_inverse (h : Stable D s) {l t : Form} (ok : inverse D l = some t) :
    eval s D f t = (eval s D f l)⁻¹ := by
  unfold inverse at ok
  split at ok
  · obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [eval_fixed,Frac.eval_inverse h e]
    simp [eval,evalWord]
  contradiction

end Form

end Erdos1020.Symbolic
end FileSymbolWords

/- Erdos1020General/SymbolLibrary.lean -/
section FileSymbolLibrary
/-! Primitive indices of each product, in the four column orders. -/

namespace Erdos1020.Symbolic
open Slice.Traces.Moments Slice.Traces.Moments.Code

set_option maxHeartbeats 13000000
set_option maxRecDepth 15000

def library : List (List Word) := [
  [[],[1],[2],[46,4],[4],[5],[6],[7],[8],[9],[4,48],[46,46,4],[46,13],[13],[14],[15],[16],[17],[4,5],[19],[20],[21],[22],[48,13],[46,46,13],[46,26],[26],[27],[28],[29],[30],[4,2],[46,4,5],[5,13],[34],[35],[36],[4,19],[38],[39],[40],[4,14],[42]],
  [[43],[44],[46,46],[46],[47],[48],[49],[50],[51],[4,4],[4,13],[54],[13,13],[56],[46,4,4],[46,54],[46,4,13],[4,26],[46,56],[46,13,13],[13,26],[46,46,4,4],[46,46,4,13],[46,4,26],[46,46,13,13],[46,13,26],[26,26],[46,46,46],[46,46,26],[46,46,46,4],[46,4,4,4],[4,4,4],[46,46,54],[46,46,46,13],[46,46,46,26],[46,4,54],[4,54],[46,4,4,13],[4,4,13],[46,46,4,26],[46,4,4,26],[4,4,26],[46,86]],
  [[86],[46,46,56],[46,4,56],[4,56],[46,91],[91],[46,26,26],[4,13,13],[4,13,26],[4,4,4,4],[13,54],[46,46,48],[46,4,48],[4,4,48],[46,46,46,46],[46,46,107],[46,4,107],[4,4,107],[46,46,50],[46,4,50],[4,4,50],[107],[108],[109],[110],[111],[112],[113],[114],[115],[116],[117],[118],[119],[13,19],[121],[122],[123],[124],[125],[126],[127],[128]],
  [[129],[130],[131],[132],[133],[134],[135],[136],[13,14],[4,27],[139],[140],[141],[142],[143],[144],[145],[146],[13,27],[148],[149],[150],[151],[152],[153],[154],[155],[156],[157],[158],[159],[160],[161],[162],[4,124],[164],[5,26],[166],[13,124],[168],[169],[170],[171]],
  [[172],[173],[174],[175],[46,5],[177],[178],[5,5],[46,19],[181],[182],[5,19],[184],[185],[19,19],[187],[188],[189],[46,14],[5,14],[192],[46,4,19],[14,19],[195],[196],[46,4,14],[14,14],[199],[46,27],[201],[46,5,13],[5,27],[204],[46,13,19],[26,19],[27,19],[208],[209],[46,13,14],[26,14],[46,4,27],[14,27],[214]],
  [[46,13,27],[26,27],[27,27],[218],[219],[220],[221],[222],[223],[224],[46,124],[226],[227],[228],[5,124],[230],[19,124],[232],[233],[46,4,124],[14,124],[236],[46,13,124],[26,124],[27,124],[240],[241],[242],[124,124],[244],[4,38],[246],[247],[5,54],[249],[250],[13,38],[252],[4,185],[254],[4,34],[256],[257]],
  [[13,34],[259],[4,118],[261],[4,133],[263],[4,115],[265],[266],[46,38],[46,34],[46,48],[46,107],[4,4,5],[4,107],[46,185],[46,127],[46,115],[46,118],[46,133],[46,1],[46,7],[46,46,5],[46,46,19],[46,46,14],[4,127],[4,5,13],[4,4,19],[4,4,14],[4,1],[4,7],[46,246],[46,136],[46,5,26],[46,166],[46,119],[46,4,38],[46,135],[46,4,34],[46,256],[46,43],[46,16],[46,46,34]],
  [[46,46,27],[46,46,4,5],[46,4,4,5],[46,46,133],[46,46,127],[46,46,4,14],[4,246],[4,136],[4,5,26],[4,166],[4,13,19],[4,119],[4,4,38],[4,13,14],[4,135],[4,4,34],[4,256],[4,4,27],[4,43],[4,16],[4,4,4,5],[46,4,133],[46,4,127],[46,4,4,14],[4,4,133],[4,4,127],[4,4,4,14],[46,244],[46,8],[46,227],[46,46,38],[46,46,118],[46,46,5,13],[46,46,115],[46,46,4,19],[46,4,118],[46,4,5,13],[46,4,115],[46,4,4,19],[46,46,185],[4,244],[4,8],[4,227]],
  [[4,4,118],[4,4,5,13],[4,4,115],[4,4,4,19],[46,4,185],[4,4,185],[350],[351],[5,56],[353],[54,19],[355],[26,38],[357],[13,185],[359],[360],[54,14],[362],[26,34],[364],[13,118],[366],[367],[368],[13,115],[370],[371],[372],[46,254],[46,146],[46,5,54],[46,249],[46,26,19],[46,250],[46,13,38],[46,252],[46,26,14],[46,257],[46,13,34],[46,259],[46,261],[4,254]],
  [[4,146],[4,5,54],[4,249],[4,26,19],[4,250],[4,13,38],[4,252],[4,26,14],[4,257],[4,13,34],[4,259],[4,261],[46,247],[4,247],[401],[402],[5,86],[404],[56,19],[406],[54,38],[408],[26,185],[410],[13,244],[412],[413],[107,13],[13,127],[5,13,13],[48,26],[107,26],[26,127],[5,13,26],[26,115],[26,118],[56,14],[424],[54,34],[426],[427],[13,246],[429]],
  [[430],[26,133],[432],[13,256],[434],[435],[13,133],[437],[438],[54,27],[440],[441],[13,119],[443],[13,135],[445],[4,145],[4,263],[448],[449],[13,166],[451],[452],[453],[454],[455],[456],[457],[458],[459],[460],[461],[462],[463],[464],[465],[466],[467],[468],[469],[470],[46,161],[46,125]],
  [[46,50],[4,161],[4,125],[4,50],[46,242],[46,162],[46,126],[46,187],[46,6],[46,46,124],[4,242],[4,162],[4,126],[4,187],[4,6],[4,4,124],[46,461],[46,464],[46,132],[46,134],[46,189],[46,15],[46,46,125],[46,4,125],[46,46,132],[4,461],[4,464],[4,132],[4,134],[4,189],[4,15],[4,4,125],[46,4,132],[4,4,132],[46,459],[46,164],[46,224],[46,226],[46,46,161],[46,4,161],[46,46,162],[46,4,162],[46,46,242]],
  [[4,459],[4,164],[4,224],[4,226],[4,4,161],[4,4,162],[46,4,242],[4,4,242],[524],[525],[526],[527],[528],[46,462],[4,462],[46,460],[4,460],[533],[13,161],[13,125],[50,13],[4,13,124],[13,242],[26,161],[26,125],[50,26],[46,26,124],[4,26,124],[26,242],[545],[546],[547],[548],[549],[550],[551],[552],[553],[554],[555],[556],[557],[558]],
  [[559],[560],[561],[562],[563],[564],[565],[566],[567],[568],[569],[570],[571],[572],[573],[574],[575],[576],[577],[578],[579],[580],[46,2],[46,177],[4,177],[46,17],[46,218],[4,17],[4,218],[46,9],[46,181],[4,9],[4,181],[592],[593],[594],[595],[596],[597],[598],[599],[600],[601]],
  [[602],[603],[604],[602,602],[603,603],[604,604],[608],[46,602],[602,603],[46,603],[612],[613],[614],[615],[616],[617],[612,612],[612,613],[613,613],[46,612],[46,614],[4,612],[4,614],[602,612],[602,614],[46,613],[612,614],[613,614],[46,615],[4,613],[4,615],[602,613],[602,615],[612,615],[613,615],[4,602],[46,616],[4,616],[602,616],[612,616],[613,616],[46,617],[4,617]],
  [[602,617],[612,617],[613,617],[4,603],[603,612],[603,613],[651],[652],[602,604],[604,652],[602,604,612],[602,652],[602,602,612],[658],[608,612],[660],[661],[604,660],[604,661],[602,604,614],[602,660],[602,661],[602,602,614],[668],[669],[608,614],[671],[604,671],[602,604,613],[602,671],[602,602,613],[676],[608,613],[678],[679],[604,678],[604,679],[602,604,615],[602,678],[602,679],[602,602,615],[686],[687]],
  [[608,615],[46,46,602],[46,46,603],[4,604],[46,46,604],[46,604],[604,608],[695],[46,608],[602,608],[602,602,602],[602,602,604],[13,604],[604,695],[4,602,604],[602,604,608],[602,602,602,604],[13,602],[602,695],[4,602,602],[602,602,608],[602,602,602,602],[710],[711],[712],[713],[714],[715],[716],[717],[718],[719],[720],[4,608],[608,608],[4,602,603],[602,603,608],[602,602,602,603],[603,608],[602,602,603],[728],[729],[46,695]],
  [[46,710],[46,728],[733],[734],[735],[736],[737],[738],[739],[740],[741],[742],[743],[744],[13,614],[614,695],[13,615],[615,695],[26,614],[614,710],[26,615],[615,710],[608,616],[608,617],[13,616],[616,695],[13,617],[617,695],[26,616],[616,710],[26,617],[617,710],[603,614],[603,615],[46,602,603],[603,661],[603,679],[46,603,608],[603,695],[603,669],[603,687],[772],[773]],
  [[774],[602,602,602,613],[602,602,602,602,613],[46,602,613],[46,602,602,613],[46,46,613],[4,602,613],[4,602,602,613],[46,4,613],[4,4,613],[602,608,613],[602,602,608,613],[46,608,613],[4,608,613],[608,608,613],[602,612,613],[602,602,612,613],[46,612,613],[4,612,613],[608,612,613],[612,612,613],[602,613,613],[602,602,613,613],[46,613,613],[4,613,613],[608,613,613],[612,613,613],[613,613,613],[602,602,671],[46,671],[4,671],[608,671],[612,671],[613,671],[808],[602,602,602,671],[46,602,671],[4,602,671],[602,608,671],[602,612,671],[602,613,671],[602,808],[602,676]],
  [[602,602,808],[602,602,676],[46,676],[4,676],[608,676],[612,676],[613,676],[824],[13,613],[613,695],[602,824],[13,602,613],[602,613,695],[602,734],[831],[26,613],[613,710],[46,808],[4,808],[608,808],[612,808],[613,808],[839],[602,839],[841],[13,671],[695,671],[844],[845],[602,711],[602,602,711],[46,711],[4,711],[608,711],[612,711],[613,711],[853],[602,853],[855],[856],[857],[858],[602,858]],
  [[602,602,858],[46,858],[4,858],[608,858],[612,858],[613,858],[866],[602,866],[868],[869],[870],[871],[46,602,711],[46,46,711],[4,602,711],[46,4,711],[4,4,711],[602,612,711],[46,612,711],[4,612,711],[612,612,711],[602,613,711],[46,613,711],[4,613,711],[612,613,711],[613,613,711],[46,853],[4,853],[612,853],[613,853],[602,602,602,615],[602,602,602,602,615],[46,602,615],[46,602,602,615],[46,602,602],[46,46,615],[4,602,615],[4,602,602,615],[46,4,615],[4,4,615],[602,608,615],[602,602,608,615],[46,608,615]],
  [[4,608,615],[608,608,615],[602,612,615],[602,602,612,615],[46,612,615],[4,612,615],[608,612,615],[612,612,615],[602,613,615],[602,602,613,615],[46,613,615],[4,613,615],[608,613,615],[612,613,615],[613,613,615],[602,602,678],[602,602,679],[46,678],[46,679],[4,678],[4,679],[608,678],[608,679],[612,678],[612,679],[613,678],[613,679],[930],[931],[602,602,602,678],[602,602,602,679],[46,602,678],[46,602,679],[4,602,678],[4,602,679],[602,608,678],[602,608,679],[602,612,678],[602,612,679],[602,613,678],[602,613,679],[602,930],[602,686]],
  [[602,687],[602,931],[602,602,930],[602,602,686],[602,602,687],[602,602,931],[46,686],[46,687],[4,686],[4,687],[608,686],[608,687],[612,686],[612,687],[613,686],[613,687],[962],[963],[964],[602,962],[13,602,615],[602,615,695],[602,737],[602,738],[602,963],[602,964],[972],[973],[46,930],[46,931],[4,930],[4,931],[608,930],[608,931],[612,930],[612,931],[613,930],[613,931],[984],[985],[602,984],[602,985],[988]],
  [[13,678],[695,678],[991],[992],[993],[994],[995],[996],[602,712],[602,602,712],[46,712],[4,712],[608,712],[612,712],[613,712],[1004],[602,1004],[1006],[1007],[1008],[1009],[602,1009],[602,602,1009],[46,1009],[4,1009],[608,1009],[612,1009],[613,1009],[1017],[602,1017],[1019],[1020],[1021],[1022],[602,1025],[602,1026],[1025],[1026],[1027],[1028],[13,679],[695,679],[1031]],
  [[1032],[1033],[46,602,712],[46,46,712],[4,602,712],[46,4,712],[4,4,712],[602,612,712],[46,612,712],[4,612,712],[612,612,712],[602,613,712],[46,613,712],[4,613,712],[612,613,712],[613,613,712],[46,1004],[4,1004],[612,1004],[613,1004],[46,1025],[4,1025],[612,1025],[613,1025],[46,602,602,602],[46,602,602,602,602],[46,46,602,602],[46,4,602],[46,4,602,602],[46,602,608],[46,602,602,608],[46,46,608],[46,4,608],[46,608,608],[46,602,612],[46,602,602,612],[46,46,612],[46,4,612],[46,608,612],[46,612,612],[5,602],[5,602,602],[5,608]],
  [[5,612],[5,613],[5,602,602,602],[46,5,602],[4,5,602],[5,602,608],[5,602,612],[5,602,613],[19,602],[14,602],[19,602,602],[14,602,602],[14,608],[14,612],[14,613],[34,602],[46,13,602],[27,602],[19,608],[19,612],[19,613],[38,602],[48,602],[48,602,602],[48,608],[48,612],[48,613],[1,602],[107,602],[107,602,602],[107,608],[107,612],[107,613],[7,602],[602,602,602,612],[602,602,602,602,612],[4,602,612],[4,602,602,612],[4,4,612],[602,608,612],[602,602,608,612],[4,608,612],[608,608,612]],
  [[602,612,612],[602,602,612,612],[4,612,612],[608,612,612],[612,612,612],[602,602,652],[46,652],[4,652],[608,652],[612,652],[613,652],[1129],[602,602,602,652],[46,602,652],[4,602,652],[602,608,652],[602,612,652],[602,613,652],[602,1129],[602,602,1129],[602,658],[602,602,658],[46,658],[4,658],[608,658],[612,658],[613,658],[1145],[602,1145],[1147],[46,1129],[4,1129],[608,1129],[612,1129],[613,1129],[1153],[602,1153],[1155],[1156],[602,713],[602,714],[602,602,713],[602,602,714]],
  [[46,713],[46,714],[4,713],[4,714],[608,713],[608,714],[612,713],[612,714],[613,713],[613,714],[1171],[1172],[602,1171],[602,1172],[1175],[1176],[1177],[1178],[1179],[1180],[1181],[602,773],[602,1181],[602,602,773],[602,602,1181],[46,773],[46,1181],[4,773],[4,1181],[608,773],[608,1181],[612,773],[612,1181],[613,773],[613,1181],[1196],[1197],[602,1196],[602,1197],[1200],[1201],[1202],[1203]],
  [[1204],[1205],[1206],[1207],[46,602,713],[46,602,714],[46,46,713],[46,46,714],[4,602,713],[4,602,714],[46,4,713],[46,4,714],[4,4,713],[4,4,714],[602,612,713],[602,612,714],[46,612,713],[46,612,714],[4,612,713],[4,612,714],[612,612,713],[612,612,714],[602,613,713],[602,613,714],[46,613,713],[46,613,714],[4,613,713],[4,613,714],[612,613,713],[612,613,714],[613,613,713],[613,613,714],[46,1171],[46,1172],[4,1171],[4,1172],[612,1171],[612,1172],[613,1171],[613,1172],[602,602,602,614],[602,602,602,602,614],[46,602,614]],
  [[46,602,602,614],[46,46,614],[4,602,614],[4,602,602,614],[46,4,614],[4,4,614],[602,608,614],[602,602,608,614],[46,608,614],[4,608,614],[608,608,614],[602,612,614],[602,602,612,614],[46,612,614],[4,612,614],[608,612,614],[612,612,614],[602,613,614],[602,602,613,614],[46,613,614],[4,613,614],[608,613,614],[612,613,614],[613,613,614],[602,602,660],[46,660],[4,660],[608,660],[612,660],[613,660],[1277],[602,602,602,660],[46,602,660],[4,602,660],[602,608,660],[602,612,660],[602,613,660],[602,1277],[602,602,1277],[602,668],[602,602,668],[46,668],[4,668]],
  [[608,668],[612,668],[613,668],[1293],[602,1293],[1295],[46,1277],[4,1277],[608,1277],[612,1277],[613,1277],[1301],[602,1301],[1303],[1304],[602,715],[602,716],[602,602,715],[602,602,716],[46,715],[46,716],[4,715],[4,716],[608,715],[608,716],[612,715],[612,716],[613,715],[613,716],[1319],[1320],[602,1319],[602,1320],[1323],[1324],[1325],[1326],[1327],[1328],[1329],[602,774],[602,1329],[602,602,774]],
  [[602,602,1329],[46,774],[46,1329],[4,774],[4,1329],[608,774],[608,1329],[612,774],[612,1329],[613,774],[613,1329],[1344],[1345],[602,1344],[602,1345],[1348],[1349],[1350],[1351],[1352],[1353],[1354],[1355],[602,602,661],[602,602,602,661],[46,602,661],[4,602,661],[602,608,661],[602,612,661],[602,613,661],[602,1377],[602,602,1377],[602,1378],[602,1379],[602,1380],[602,1381],[602,1382],[602,1383],[602,602,669],[46,661],[4,661],[608,661],[612,661]],
  [[613,661],[1377],[1378],[1379],[1380],[1381],[1382],[1383],[602,669],[46,669],[4,669],[608,669],[612,669],[613,669],[1390],[602,1390],[1392],[1393],[1394],[1395],[1396],[1397],[602,736],[46,1377],[4,1377],[608,1377],[612,1377],[613,1377],[1404],[1405],[1406],[1407],[1408],[1409],[1410],[46,602,715],[46,602,716],[46,46,715],[46,46,716],[4,602,715],[4,602,716],[46,4,715],[46,4,716]],
  [[4,4,715],[4,4,716],[602,612,715],[602,612,716],[46,612,715],[46,612,716],[4,612,715],[4,612,716],[612,612,715],[612,612,716],[602,613,715],[602,613,716],[46,613,715],[46,613,716],[4,613,715],[4,613,716],[612,613,715],[612,613,716],[613,613,715],[613,613,716],[46,1319],[46,1320],[4,1319],[4,1320],[612,1319],[612,1320],[613,1319],[613,1320],[46,1380],[46,1381],[4,1380],[4,1381],[612,1380],[612,1381],[613,1380],[613,1381],[4,602,602,602],[4,4,602],[4,602,608],[124,602],[124,602,602],[13,602,602],[13,608]],
  [[13,612],[125,602],[124,608],[124,612],[124,613],[161,602],[50,602],[50,602,602],[50,608],[50,612],[50,613],[187,602],[6,602],[602,717],[602,602,717],[46,717],[4,717],[608,717],[612,717],[613,717],[1482],[602,1482],[1484],[1485],[1486],[602,719],[602,602,719],[46,719],[4,719],[608,719],[612,719],[613,719],[1494],[602,1494],[1496],[1497],[1498],[1499],[46,602,717],[46,46,602,613],[46,602,719],[46,46,717],[46,46,46,613]],
  [[46,46,719],[4,602,717],[46,4,602,613],[4,602,719],[46,4,717],[46,46,4,613],[46,4,719],[4,4,717],[46,4,4,613],[4,4,719],[602,612,717],[46,602,612,613],[602,612,719],[46,612,717],[46,46,612,613],[46,612,719],[4,612,717],[46,4,612,613],[4,612,719],[612,612,717],[46,612,612,613],[612,612,719],[602,613,717],[46,602,613,613],[602,613,719],[46,613,717],[46,46,613,613],[46,613,719],[4,613,717],[46,4,613,613],[4,613,719],[612,613,717],[46,612,613,613],[612,613,719],[613,613,717],[46,613,613,613],[613,613,719],[46,1482],[46,46,671],[46,1494],[4,1482],[46,4,671],[4,1494]],
  [[612,1482],[46,612,671],[612,1494],[613,1482],[46,613,671],[613,1494],[602,718],[602,602,718],[46,718],[4,718],[608,718],[612,718],[613,718],[1561],[602,1561],[1563],[1564],[1565],[602,720],[602,602,720],[46,720],[4,720],[608,720],[612,720],[613,720],[1573],[602,1573],[1575],[1576],[1577],[1578],[602,1581],[602,1582],[1581],[1582],[1583],[1584],[1585],[1586],[46,602,718],[46,46,602,615],[46,602,720],[46,46,718]],
  [[46,46,46,615],[46,46,720],[4,602,718],[46,4,602,615],[4,602,720],[46,4,718],[46,46,4,615],[46,4,720],[4,4,718],[46,4,4,615],[4,4,720],[602,612,718],[46,602,612,615],[602,612,720],[46,612,718],[46,46,612,615],[46,612,720],[4,612,718],[46,4,612,615],[4,612,720],[612,612,718],[46,612,612,615],[612,612,720],[602,613,718],[46,602,613,615],[602,613,720],[46,613,718],[46,46,613,615],[46,613,720],[4,613,718],[46,4,613,615],[4,613,720],[612,613,718],[46,612,613,615],[612,613,720],[613,613,718],[46,613,613,615],[613,613,720],[46,1561],[46,46,678],[46,1573],[4,1561],[46,4,678]],
  [[4,1573],[612,1561],[46,612,678],[612,1573],[613,1561],[46,613,678],[613,1573],[46,1581],[46,46,679],[46,1582],[4,1581],[46,4,679],[4,1582],[612,1581],[46,612,679],[612,1582],[613,1581],[46,613,679],[613,1582],[2,602],[177,602],[1655],[602,1655],[602,602,1655],[46,1655],[4,1655],[608,1655],[612,1655],[613,1655],[1663],[602,1663],[1665],[1666],[1667],[1668],[602,1668],[602,602,1668],[46,1668],[4,1668],[608,1668],[612,1668],[613,1668],[1676]],
  [[602,1676],[1678],[1679],[1680],[1681],[1682],[602,1682],[602,602,1682],[46,1682],[4,1682],[608,1682],[612,1682],[613,1682],[1690],[602,1690],[1692],[1693],[1694],[1695],[602,1695],[602,602,1695],[46,1695],[4,1695],[608,1695],[612,1695],[613,1695],[1703],[602,1703],[1705],[1706],[1707],[1708],[602,1711],[602,1712],[1711],[1712],[1713],[1714],[1715],[1716],[4,4,602,602],[46,4,4,602],[46,46,4,602]],
  [[4,13,602],[4,695],[608,695],[602,602,695],[4,602,695],[46,602,695],[46,4,695],[13,695],[695,695],[26,602],[26,608],[26,602,602],[4,26,602],[46,26,602],[26,695],[4,710],[602,710],[608,710],[602,602,710],[4,602,710],[46,602,710],[46,4,710],[13,710],[695,710],[26,710],[710,710],[46,46,46,602],[46,46,695],[46,46,710],[4,4,608],[4,4,4,602],[4,4,695],[4,4,710],[612,695],[26,612],[612,710],[604,612],[604,613],[603,604],[13,603],[602,604,604],[46,602,604],[4,4,604]],
  [[4,604,604],[604,604,604],[4,604,612],[604,604,612],[604,612,612],[4,604,613],[604,604,613],[604,612,613],[604,613,613],[46,4,604],[46,604,604],[46,604,612],[46,604,613],[4,4,603],[602,603,604],[4,603,604],[603,604,604],[602,603,612],[4,603,612],[603,604,612],[603,612,612],[602,603,613],[4,603,613],[603,604,613],[603,612,613],[603,613,613],[46,4,603],[46,603,604],[46,603,612],[46,603,613],[602,602,616],[602,602,617],[4,602,616],[4,602,617],[4,4,616],[4,4,617],[604,614],[604,616],[604,615],[604,617],[602,604,616],[602,604,617],[4,604,614]],
  [[4,604,616],[4,604,615],[4,604,617],[604,604,614],[604,604,616],[604,604,615],[604,604,617],[602,612,616],[602,612,617],[4,612,616],[4,612,617],[604,612,614],[604,612,616],[604,612,615],[604,612,617],[612,612,616],[612,612,617],[602,613,616],[602,613,617],[4,613,616],[4,613,617],[604,613,614],[604,613,616],[604,613,615],[604,613,617],[612,613,616],[612,613,617],[613,613,616],[613,613,617],[46,602,616],[46,602,617],[46,4,616],[46,4,617],[46,604,614],[46,604,616],[46,604,615],[46,604,617],[46,612,616],[46,612,617],[46,613,616],[46,613,617],[46,46,616],[46,46,617]],
  [[4,604,608],[4,602,602,604],[604,604,608],[602,602,604,604],[604,608,612],[602,602,604,612],[604,608,613],[602,602,604,613],[46,604,608],[46,602,602,604],[4,602,602,603],[4,4,602,603],[602,602,603,604],[4,602,603,604],[602,603,604,604],[602,602,603,612],[4,602,603,612],[602,603,604,612],[602,603,612,612],[602,602,603,613],[4,602,603,613],[602,603,604,613],[602,603,612,613],[602,603,613,613],[46,602,602,603],[46,4,602,603],[46,602,603,604],[46,602,603,612],[46,602,603,613],[46,46,602,603],[46,46,46,612],[46,46,4,612],[46,46,602,612],[46,46,612,612],[46,4,4,612],[4,4,4,612],[4,4,602,612],[4,4,612,612],[4,4,4,613],[4,4,602,613],[4,4,612,613],[4,4,613,613]]]

def letters (i : ℕ) := ((library[i/43]?.getD [])[i%43]?).getD []
def decode (w : Word) : Column := w.map Tape.keyAt

theorem decode_library : library.map (List.map decode) = shelf := by code_refl

theorem decode_letters (i : ℕ) : decode (letters i) = standard.col i := by
  change decode (letters i) = rowAt (shelf[i/43]?.getD []) (i%43)
  rw [← decode_library,letters,rowAt,List.getElem?_map]
  cases library[i/43]? with
  | none => simp [decode]
  | some a =>
    simp only [Option.map_some,Option.getD_some,List.getElem?_map]
    cases a[i%43]? <;> rfl

theorem map_letters (l : List ℕ) : (l.map letters).map decode = l.map standard.col := by
  rw [List.map_map,show decode ∘ letters = standard.col from funext decode_letters]


theorem bulkWide_words : (bulkWideIDs.map letters).map decode =
    BulkWide.columns := by rw [map_letters]; code_refl

theorem bulkBase_words : (bulkBaseIDs.map letters).map decode =
    BulkBase.columns := by rw [map_letters]; code_refl

theorem starWide_words : (starWideIDs.map letters).map decode =
    StarWide.columns := by rw [map_letters]; code_refl

theorem starBase_words : (starBaseIDs.map letters).map decode =
    StarBase.columns := by rw [map_letters]; code_refl

end Erdos1020.Symbolic
end FileSymbolLibrary

/- Erdos1020General/SymbolOps.lean -/
section FileSymbolOps
/-! Lift all arithmetic on moments to operations that can reject a proposed division. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

def ops (D : Bank) (args : Scalar → Input) : Tape.Ops Input where
  input i := some (Form.atom [i])
  arg := args
  zero := tag 0
  one := tag 1
  nat := tag
  add := combine (Form.plus D)
  sub x y := combine (Form.plus D) x (y.map (Form.neg D))
  mul := combine (Form.prod D)
  div x y := combine (Form.prod D) x (y.bind (Form.inverse D))
  neg x := x.map (Form.neg D)
  pow x n := x.map fun p => Form.power D p n

def Holds (s : Point) (D : Bank) (f : Key → ℝ) (u : Input) (x : ℝ) :=
  ∀ p : Form, u = some p → Form.eval s D f p = x

variable {s : Point} {D : Bank} {f : Key → ℝ}
namespace Holds
variable {u v : Input} {x y : ℝ}

theorem some_iff {p : Form} : Holds s D f (some p) x ↔ Form.eval s D f p = x := by
  simp [Holds]

theorem tag_ok (s : Point) (D : Bank) (f : Key → ℝ) (n : ℕ) :
    Holds s D f (tag n) n := by simp [tag,some_iff]

theorem map {a : Form → Form} {b : ℝ → ℝ}
    (hu : Holds s D f u x)
    (e : ∀ p, Form.eval s D f (a p) = b (Form.eval s D f p)) :
    Holds s D f (u.map a) (b x) := by
  intro t eq
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp eq
  rw [e,hu p hp]

theorem pair {a : Form → Form → Form} {b : ℝ → ℝ → ℝ}
    (hu : Holds s D f u x) (hv : Holds s D f v y)
    (e : ∀ p q, Form.eval s D f (a p q) = b (Form.eval s D f p) (Form.eval s D f q)) :
    Holds s D f (combine a u v) (b x y) := by
  intro t eq
  obtain ⟨p,hp,w⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp w
  rw [e,hu p hp,hv q hq]

theorem inv (h : Stable D s) (hu : Holds s D f u x) :
    Holds s D f (u.bind (Form.inverse D)) x⁻¹ := by
  intro t eq
  obtain ⟨p,hp,w⟩ := Option.bind_eq_some_iff.mp eq
  rw [Form.eval_inverse f h w,hu p hp]

theorem sound (h : Stable D s) (f : Key → ℝ)
    {args : Scalar → Input} {t : Scalar → ℝ}
    (ha : ∀ i, Holds s D f (args i) (t i)) :
    Tape.Sound (ops D args) (Holds s D f) t f where
  input i := by simp [ops,some_iff,evalWord]
  arg := ha
  zero := by simpa [ops] using tag_ok s D f 0
  one := by simpa [ops] using tag_ok s D f 1
  nat := tag_ok s D f
  add a b := pair (b := (·+·)) a b (Form.eval_plus f h)
  sub a b := by
    rw [sub_eq_add_neg]
    exact pair (b := (·+·)) a (map (b := Neg.neg) b (Form.eval_neg f h))
      (Form.eval_plus f h)
  mul a b := pair (b := (·*·)) a b (Form.eval_prod f h)
  div a b := by
    rw [div_eq_mul_inv]
    exact pair (b := (·*·)) a (inv h b) (Form.eval_prod f h)
  neg a := map (b := Neg.neg) a (Form.eval_neg f h)
  pow n a := map (b := (·^n)) a (fun p => Form.eval_power f h p n)

end Holds

end Erdos1020.Symbolic
end FileSymbolOps
