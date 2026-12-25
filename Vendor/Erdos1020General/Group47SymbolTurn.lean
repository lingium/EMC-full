module

public import Vendor.Erdos1020General.Group39SymbolOrder
public import Vendor.Erdos1020General.Group46TapeOut11

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/SymbolTurn.lean -/
section FileSymbolTurn
/-! Reverse homogeneous powers, expanding the upper weight only when necessary. -/

namespace Erdos1020.Symbolic

structure Degree where
  m : Nat := 0
  r : Nat := 0
  deriving Repr, DecidableEq

namespace Degree

def add (a b : Degree) : Degree := ⟨a.m+b.m,a.r+b.r⟩
def minus (a b : Degree) : Degree := ⟨a.m-b.m,a.r-b.r⟩
def ex (a : Degree) : Power := {m := a.m, r := a.r}

def degree : P → Degree
  | [] => {}
  | (x,_)::t =>
    let d := degree t
    ⟨max d.m x.m,max d.r x.r⟩

def total (D : Bank) : List Nat → Degree
  | [] => {}
  | i::t => (degree (entry D i)).add (total D t)

def swap (d : Degree) (x : Power) : Power := {x with m := d.m-x.m, r := d.r-x.r}

def turn (d : Degree) (p : P) : P :=
  p.map fun (x,v) => (d.swap x,v)

def ground (p : P) := turn (degree p) p

def upper : P := [({m := 1,g := 1},1), ({b := 1},1)]

def replace (x : Power) (v : Int) : P :=
  P.mul [({x with B := 0},v)] (P.power upper x.B)

def expand (p : P) : P :=
  p.foldr (fun a l => P.plus (replace a.1 a.2) l) []

def align (d : Degree) (p : P) : Option P :=
  let v := (degree p).minus d
  if v = {} then some (turn d p)
  else P.quotient (expand (turn (d.add v) p)) [(v.ex,1)]

end Degree

def reversed (D : Bank) := D.map Degree.ground

def regular (D : Bank) (a : Frac) : Option Frac :=
  ((Degree.total D a.ds).align a.num).map fun p => ⟨p,a.ds⟩

end Erdos1020.Symbolic
end FileSymbolTurn

/- Erdos1020General/SymbolRoute.lean -/
section FileSymbolRoute
/-! A small index for identifying equal lists and polynomials. Every returned position
is checked by the arithmetic that uses it. No property of the numeric key is required. -/

namespace Erdos1020.Symbolic
variable {K α : Type}

class Bucket (K : Type) where
  code : K → Nat

namespace Bucket

def mix (p v : Nat) := (p * 1000003 + v + 1) % 67108859

def word (l : Word) : Nat := l.foldl mix 1

instance : Bucket Word := ⟨word⟩
instance : Bucket Nat := ⟨id⟩
instance : Bucket Power := ⟨fun p => p.index % 67108859⟩
instance : Bucket Frac := ⟨fun x => x.num.foldl
  (fun h a => mix (mix h (code a.1)) (a.2.natAbs*2 + if a.2 < 0 then 1 else 0)) (word x.ds)⟩

end Bucket

inductive Tree (K α : Type) where
  | empty
  | leaf (vals : List (K × α))
  | branch (l r : Tree K α)

namespace Tree

def entries : Tree K α → List (K × α) → List (K × α)
  | empty, l => l
  | leaf v, l => v ++ l
  | branch a b, l => entries a (entries b l)

variable [DecidableEq K]

def fetch (x : K) : List (K × α) → Option α
  | [] => none
  | (y,a)::l => if x = y then some a else fetch x l

def put (x : K) (z : α) : List (K × α) → List (K × α)
  | [] => [(x,z)]
  | (y,a)::l => if x = y then (x,z)::l else (y,a)::put x z l

def find (x : K) : Tree K α → Nat → Option α
  | empty, _ => none
  | leaf v, _ => fetch x v
  | branch a b, n => if n%2 = 0 then find x a (n/2) else find x b (n/2)

def set (x : K) (v : α) : Nat → Tree K α → Nat → Tree K α
  | 0, t, _ => leaf (put x v (entries t []))
  | d+1, t, n =>
    let (a,b) := match t with | branch a b => (a,b) | _ => (empty,empty)
    if n%2 = 0 then branch (set x v d a (n/2)) b
    else branch a (set x v d b (n/2))

end Tree

structure Lookup (K α : Type) where
  root : Tree K α := .empty

namespace Lookup

def toList (d : Lookup K α) := d.root.entries []

variable [Bucket K] [DecidableEq K]

def read (d : Lookup K α) (x : K) := d.root.find x (Bucket.code x)
def getD (d : Lookup K α) (x : K) (v : α) := (d.read x).getD v
def insert (d : Lookup K α) (x : K) (v : α) : Lookup K α :=
  ⟨Tree.set x v 14 d.root (Bucket.code x)⟩

def ofList (l : List (K × α)) : Lookup K α :=
  l.foldl (fun d q => d.insert q.1 q.2) {}

def trial := ofList ([(56,42),(16440,13),(56,21)] : List (Nat × Nat))

theorem collision :
    trial.getD 56 0 = 21 ∧ trial.getD 16440 0 = 13 ∧ trial.getD 32824 1 = 1 ∧
    trial.toList.length = 2 := by decide +kernel

theorem words : (ofList [([0,5],23),([4],65)] : Lookup Word Nat).getD [0,5] 0 = 23 := by
  decide +kernel

end Lookup

end Erdos1020.Symbolic
end FileSymbolRoute

/- Erdos1020General/SymbolBundle.lean -/
section FileSymbolBundle
/-! Regroup repeated coefficients. The evaluator checks the result by unpacking it. -/

namespace Erdos1020.Symbolic

/-- A packed list of coefficient indices. A bunch groups positions within
one output column that use the same coefficient. -/
structure Bunch where
  id : Nat
  rows : List Nat
  deriving Repr

structure Layout where
  palette : Array Frac
  cols : Array (List Bunch)
  deriving Repr

abbrev Cell := Nat × Nat × Frac

def flatten (a : List (Terms Nat Frac)) : List Cell :=
  a.zipIdx.flatMap fun (line,i) => line.map fun (j,q) => (i,j,q)

def coefficient (v : Array Frac) (i : Nat) := v[i]?.getD (Frac.nat 0)

def present (v : Array Frac) (j : Nat) (b : Bunch) : List Cell :=
  b.rows.map fun i => (i,j,coefficient v b.id)

def restore (t : Layout) : List Cell :=
  t.cols.toList.zipIdx.flatMap fun (L,j) => L.flatMap (present t.palette j)

def before (a b : Cell) :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1))

def agrees (a : List (Terms Nat Frac)) (t : Layout) :=
  decide (Sequence.sort (flatten a) before = Sequence.sort (restore t) before)

def buildLayout (n : Nat) (a : List (Terms Nat Frac)) : Layout := Id.run do
  let mut seen : Lookup Frac Nat := {}
  let mut palette := #[]
  let mut grid : Array (Lookup Nat (List Nat)) := Array.replicate n {}
  for (i,j,q) in flatten a do
    let k := seen.getD q palette.size
    if k == palette.size then
      palette := palette.push q
      seen := seen.insert q k
    grid := grid.modify j fun d => d.insert k (i::d.getD k [])
  let cols := grid.map fun entries =>
    entries.toList.map fun (k,rows) => Bunch.mk k rows
  return ⟨palette,cols⟩

def pack (n : Nat) (a : List (Terms Nat Frac)) : Option Layout :=
  let t := buildLayout n a
  if t.cols.size = n ∧ agrees a t then some t else none

/-- Store the powers shared between integer linear forms. -/
structure Linear where
  powers : Array Power
  forms : Array (Terms Nat Int)
  deriving Repr

def powerAt (v : Array Power) (i : Nat) : Power := v[i]?.getD {}

def restoreLinear (t : Linear) : Array P :=
  t.forms.map fun l => l.map fun (i,c) => (powerAt t.powers i,c)

def linearize (ps : Array P) : Linear := Id.run do
  let mut seen : Lookup Power Nat := {}
  let mut powers := #[]
  let mut out := #[]
  for p in ps do
    let mut keys := []
    for (x,c) in p do
      let i := seen.getD x powers.size
      if i == powers.size then
        powers := powers.push x
        seen := seen.insert x i
      keys := (i,c)::keys
    out := out.push keys.reverse
  return ⟨powers,out⟩

def lines (ps : Array P) : Option Linear :=
  let t := linearize ps
  if restoreLinear t = ps then some t else none

end Erdos1020.Symbolic
end FileSymbolBundle

/- Erdos1020General/SymbolIndex.lean -/
section FileSymbolIndex
/-! Resolve product words to positions and check every lookup against the full list. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

/-- The hash table is used for lookup speed. The check compares the entire
word with the list at the suggested position. -/
abbrev Routing := Lookup Word ℕ
abbrev Line := Terms ℕ Frac

def columns (k : ℕ) (z : Region) := ((products k z).map sorted).toArray
def routes (c : Array Word) : Routing := Lookup.ofList c.toList.zipIdx

def priced (c : Array Word) (d : Routing) (x : Word × Frac) : Option (ℕ × Frac) :=
  let i := d.getD x.1 0
  if c[i]? = some x.1 then some (i,x.2) else none

def resolve (c : Array Word) (l : List Form) : Option (List Line) :=
  let d := routes c
  l.mapM (List.mapM (priced c d))

def indexed (m r : ℕ) (z : Region) :=
  (assemble (table m r z)).bind (resolve (columns (m+1) z))

noncomputable def costAt (s : Point) (D : Bank) (u : ℕ → ℝ) (x : ℕ × Frac) :=
  u x.1 * Frac.eval s D x.2

noncomputable def score (s : Point) (D : Bank) (u : ℕ → ℝ) (l : Line) :=
  (l.map (costAt s D u)).sum

theorem travel {l : List α} {t : List β} {f : α → Option β} {u : α → K} {v : β → K}
    (h : ∀ x y, f x = some y → v y = u x) (ok : l.mapM f = some t) :
    t.map v = l.map u := by
  induction l generalizing t with
  | nil => simp at ok; simp [← ok]
  | cons a l ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨b,hb,q,hq,rfl⟩ := ok
    rw [List.map_cons,List.map_cons,h a b hb,ih hq]

theorem priced_ok {d : Routing} {x : Word × Frac} {y : ℕ × Frac}
    (g : priced (columns (m+1) z) d x = some y)
    (s : Point) (D : Bank) (f : Key → ℝ) :
    costAt s D (coordinate m z f) y = evalWord f x.1 * Frac.eval s D x.2 := by
  unfold priced at g
  dsimp only at g
  split at g
  · rename_i e; cases g
    simp only [columns,List.getElem?_toArray,List.getElem?_map] at e
    obtain ⟨w,hw,eq⟩ := Option.map_eq_some_iff.mp e
    simp only [costAt,coordinate,← at_decode,wordAt,hw,Option.getD_some]
    rw [← eq,eval_sorted]
    simp [decode,evalWord,Function.comp_def]
  contradiction

theorem resolve_ok {l : List Form} {t : List Line}
    (g : resolve (columns (m+1) z) l = some t)
    (s : Point) (D : Bank) (f : Key → ℝ) :
    t.map (score s D (coordinate m z f)) = l.map (Form.eval s D f) := by
  apply travel _ g
  intro u v e
  exact congrArg List.sum (travel (fun _ _ q => priced_ok q s D f) e)

theorem indexed_ok {t : List Line} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (g : indexed m r z = some t) (f : Key → ℝ) :
    t.map (score (actual m r) Gate.bank (coordinate m z f)) = program m r z f := by
  obtain ⟨l,e,h⟩ := Option.bind_eq_some_iff.mp g
  rw [resolve_ok h,rows_ok hm hr z e]

end Erdos1020.Symbolic
end FileSymbolIndex

/- Erdos1020General/SymbolAreas.lean -/
section FileSymbolAreas
/-! Compute the rational functions once in each of the 35 presentations. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

def sample : Wire.Area → ℕ × ℕ
  | .four => (2,3)
  | .grid => (4,3)
  | .x => (24,3)
  | .y => (4,24)
  | .corner => (24,24)

def presentation (a : Wire.Area) (z : Region) :=
  indexed (sample a).1 (sample a).2 z

theorem sample_eq (a : Wire.Area) : Wire.area (sample a).1 (sample a).2 = a := by
  cases a <;> rfl

theorem patterns {p q : ℕ} (e : Wire.area m r = Wire.area p q) :
    (m+1 ≤ 4) = (p+1 ≤ 4) ∧ (25 ≤ m+1 ∧ 24 ≤ r) = (25 ≤ p+1 ∧ 24 ≤ q) := by
  constructor
  · have g := Wire.area_four (m := m) (r := r)
    rw [e,Wire.area_four] at g
    apply propext; omega
  rw [propext Wire.area_corner.symm,e,Wire.area_corner]

theorem same_fees {p q : ℕ} (e : Wire.area m r = Wire.area p q) (z : Region) :
    fees (m+1) r z = fees (p+1) q z := by
  obtain ⟨a,b⟩ := patterns e
  cases z <;> simp only [fees,a,b]

theorem same_products {p q : ℕ} (e : Wire.area m r = Wire.area p q) (z : Region) :
    products (m+1) z = products (p+1) z := by
  simp only [products,sequence,(patterns e).1]

theorem same_table {p q : ℕ} (e : Wire.area m r = Wire.area p q) (z : Region) :
    table m r z = table p q z := by
  simp only [table,Tape.matrix,Tape.supplement,e,column,wordAt,same_products e,
    (patterns e).1,same_fees e]

theorem same_indexed {p q : ℕ} (e : Wire.area m r = Wire.area p q) (z : Region) :
    indexed m r z = indexed p q z := by
  rw [indexed,indexed,same_table e]
  simp only [columns,same_products e]

theorem presentation_eq (m r : ℕ) (z : Region) :
    presentation (Wire.area m r) z = indexed m r z :=
  same_indexed (sample_eq _) z

theorem presentation_ok {l : List Line} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (h : presentation (Wire.area m r) z = some l) (f : Key → ℝ) :
    l.map (score (actual m r) Gate.bank (coordinate m z f)) = program m r z f := by
  rw [presentation_eq] at h
  exact indexed_ok hm hr h f

end Erdos1020.Symbolic
end FileSymbolAreas

/- Erdos1020General/SymbolReciprocal.lean -/
section FileSymbolReciprocal
/-! A shared nonzero scale for the numerator and all denominator factors. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

noncomputable def Point.flip (s : Point) : Point :=
  ⟨{s.toVars with m := s.m⁻¹, r := s.r⁻¹},s.g⟩

def Balanced (s : Point) := s.B = s.b + s.m*s.g

namespace Degree
variable {s : Point} {d : Degree} {p : P}
noncomputable def scale (s : Point) (d : Degree) := s.m^d.m * s.r^d.r

theorem flip_nz (h : Wire.Safe s.toVars) (d : Degree) : scale s.flip d ≠ 0 := by
  have hm : 0 < s.m := lt_of_lt_of_le (by norm_num) h.hm
  have hr : 0 < s.r := lt_of_lt_of_le (by norm_num) h.hr
  simp only [scale,Point.flip]
  positivity

theorem scale_add (s : Point) (a b : Degree) :
    scale s (a.add b) = scale s a * scale s b := by
  simp only [scale,add,pow_add]
  ring

theorem scale_single (s : Point) (a : Degree) :
    P.eval s [(a.ex,1)] = scale s a := by
  simp [scale,ex,Power.atPoint]

theorem reverse_pow {x : ℝ} (hx : 0 < x) (h : i ≤ j) :
    (x⁻¹)^(j-i) = (x⁻¹)^j * x^i := by
  conv_rhs => lhs; rhs; rw [← Nat.sub_add_cancel h]
  rw [pow_add,mul_assoc,inv_pow x i,inv_mul_cancel₀ (pow_ne_zero i hx.ne'),mul_one]

theorem swap_eval (h : Wire.Safe s.toVars) (a : Power)
    (u : a.m ≤ d.m) (v : a.r ≤ d.r) :
    Power.atPoint s.flip (swap d a) = scale s.flip d * Power.atPoint s a := by
  have hm : 0 < s.m := lt_of_lt_of_le (by norm_num) h.hm
  have hr : 0 < s.r := lt_of_lt_of_le (by norm_num) h.hr
  simp only [scale,Power.atPoint,Point.flip,swap,reverse_pow hm u,reverse_pow hr v]
  ring

theorem turn_eval (h : Wire.Safe s.toVars)
    (u : (degree p).m ≤ d.m) (v : (degree p).r ≤ d.r) :
    P.eval s.flip (turn d p) = scale s.flip d * P.eval s p := by
  induction p with
  | nil => simp [turn]
  | cons x l ih =>
    rcases x with ⟨x,c⟩
    simp only [degree,max_le_iff] at u v
    change P.eval s.flip ((swap d x,c)::turn d l) = _
    simp only [P.eval,val_cons,swap_eval h x u.2 v.2] at ih ⊢
    rw [ih u.1 v.1,mul_add,mul_assoc]

theorem reversed_entry (D : Bank) (i : ℕ) :
    entry (reversed D) i = ground (entry D i) := by
  simp only [reversed,entry,Array.getElem?_map]
  cases D[i]? <;> rfl

theorem reverse_den (h : Wire.Safe s.toVars) (D : Bank) (l : List ℕ) :
    den s.flip (reversed D) l = scale s.flip (total D l) * den s D l := by
  induction l with
  | nil => simp [scale,total]
  | cons i l ih =>
    rw [den_cons,den_cons,reversed_entry,ground,turn_eval h (le_refl _) (le_refl _),
      ih,total,scale_add]
    ring

end Degree

end Erdos1020.Symbolic
end FileSymbolReciprocal

/- Erdos1020General/SymbolRegular.lean -/
section FileSymbolRegular
/-! Remove possible extra powers of the reciprocal variables by an exact identity. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

namespace Degree
variable {s : Point} {d : Degree} {p q : P}

theorem eval_upper (e : Balanced s) : P.eval s upper = s.B := by
  simp [upper,P.eval,Power.atPoint]
  rw [add_comm]
  exact e.symm

theorem eval_replace (e : Balanced s) (x : Power) (v : ℤ) :
    P.eval s (replace x v) = Power.atPoint s x * (v : ℝ) := by
  rw [replace,P.eval_mul,P.eval_power,eval_upper e,P.eval_atom]
  simp only [Power.atPoint,pow_zero]
  ring

theorem eval_expand (e : Balanced s) (p : P) :
    P.eval s (expand p) = P.eval s p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨x,v⟩
    change P.eval s (P.plus (replace x v) (expand l)) = _
    rw [P.eval_plus,eval_replace e,ih]
    simp only [P.eval,val_cons]

theorem eval_align (h : Wire.Safe s.toVars) (e : Balanced s.flip)
    (ok : align d p = some q) :
    P.eval s.flip q = scale s.flip d * P.eval s p := by
  unfold align at ok
  dsimp only at ok
  split at ok
  · rename_i eq; cases ok
    have a := congrArg Degree.m eq
    have b := congrArg Degree.r eq
    simp only [minus] at a b
    exact turn_eval h (by omega) (by omega)
  let v := (degree p).minus d
  have a : (degree p).m ≤ (d.add v).m := by simp only [v,minus,add]; omega
  have b : (degree p).r ≤ (d.add v).r := by simp only [v,minus,add]; omega
  have eq := P.quotient_ok ok s.flip
  rw [scale_single,eval_expand e,turn_eval h a b,scale_add] at eq
  apply mul_right_cancel₀ (flip_nz h v)
  rw [eq]
  ring

end Degree

theorem reverse_valid {s : Point} {D : Bank} (h : Wire.Safe s.toVars)
    (g : Stable D s) : Stable (reversed D) s.flip := by
  intro i
  rw [Degree.reversed_entry,Degree.ground,Degree.turn_eval h (le_refl _) (le_refl _)]
  exact mul_ne_zero (Degree.flip_nz h _) (g i)

theorem regular_eval {s : Point} {D : Bank} {a b : Frac}
    (h : Wire.Safe s.toVars) (e : Balanced s.flip) (ok : regular D a = some b) :
    Frac.eval s.flip (reversed D) b = Frac.eval s D a := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [Frac.eval,Degree.eval_align h e hp,Degree.reverse_den h]
  rw [mul_div_mul_left _ _ (Degree.flip_nz h _)]

end Erdos1020.Symbolic
end FileSymbolRegular

/- Erdos1020General/SymbolInput.lean -/
section FileSymbolInput
/-! Identify the reciprocal coordinates with the exact seven scalar inputs. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

noncomputable def target (x : Inputs) : Point :=
  ⟨⟨x.x,x.y,x.b,x.B,x.bt,x.Bt⟩,x.change/(1-x.x*x.y)⟩

theorem actual_ok (hm : 2 ≤ m) (hr : 3 ≤ r) :
    Wire.Safe (actual m r).toVars := Wire.safe hm hr

theorem balance (hm : 2 ≤ m) (r : ℕ) : Balanced (actual m r).flip := by
  have n : (m : ℝ) ≠ 0 := by positivity
  simp only [Balanced,actual,Point.flip,Wire.source]
  field_simp
  ring

theorem gap_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (exactInputs m r).change / (1 - reciprocal m * reciprocal r) =
    ((Wire.source m r).B - (Wire.source m r).b) * (m : ℝ) := by
  have diff : (exactInputs m r).change =
      ((Wire.source m r).B - (Wire.source m r).b) * ((m : ℝ) - reciprocal r) := by
    conv_lhs => rw [← fixed_eq hm hr]
    simp only [fixed,Wire.source,point_eq hm (by omega : 2 ≤ r),point_eq (k := m+1) (by omega)
      (by omega : 2 ≤ r)]
  have g : 0 < 1 - reciprocal m * reciprocal r := by
    have e := rec_lt hm
    have v := rec_lt (show 2 ≤ r by omega)
    have a := rec_pos (show 1 ≤ m by omega)
    nlinarith
  rw [diff,div_eq_iff g.ne']
  have n : (m : ℝ) ≠ 0 := by positivity
  rw [show reciprocal m = 1/(m:ℝ) from rfl]
  field_simp

theorem target_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    target (exactInputs m r) = (actual m r).flip := by
  unfold target
  change Point.mk _ ((exactInputs m r).change / (1-reciprocal m*reciprocal r)) = _
  rw [gap_eq hm hr]
  simp [actual,exactInputs,Point.flip,reciprocal,Wire.source]

def convertTerm (x : ℕ × Frac) :=
  (regular Gate.bank x.2).map (fun u => (x.1,u))

def converted (a : Wire.Area) (z : Region) : Option (List Line) :=
  (presentation a z).bind (List.mapM (List.mapM convertTerm))

theorem converted_ok {l : List Line} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (h : converted (Wire.area m r) z = some l) (f : Key → ℝ) :
    l.map (score (target (exactInputs m r)) (reversed Gate.bank) (coordinate m z f)) =
      program m r z f := by
  obtain ⟨v,hv,hl⟩ := Option.bind_eq_some_iff.mp h
  rw [← presentation_ok hm hr hv f,target_eq hm hr]
  apply travel _ hl
  intro u w hw
  unfold score
  apply congrArg List.sum
  apply travel _ hw
  intro x y he
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp he
  simp only [costAt,regular_eval (actual_ok hm hr) (balance hm r) hp]

end Erdos1020.Symbolic
end FileSymbolInput

/- Erdos1020General/SymbolWeights.lean -/
section FileSymbolWeights
/-! The sparse regrouping preserves the entire weighted sum for any real weights. -/

namespace Erdos1020.Symbolic
open Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r : ℕ} {z : Region}

noncomputable section

def weighted (w : ℕ → ℝ) (l : List ℝ) :=
  (l.zipIdx.map fun x => w x.2 * x.1).sum

def amount (s : Point) (D : Bank) (u w : ℕ → ℝ) (x : Cell) :=
  w x.1 * costAt s D u x.2

def charge (s : Point) (D : Bank) (v : Array Frac) (w : ℕ → ℝ) (b : Bunch) :=
  (b.rows.map w).sum * Frac.eval s D (coefficient v b.id)

def gathered (s : Point) (D : Bank) (t : Layout) (w : ℕ → ℝ) : List ℝ :=
  t.cols.toList.map fun bs => (bs.map (charge s D t.palette w)).sum

theorem distribute {g : α → List β} {v : β → ℝ} {a : α → ℝ}
    (l : List α) (h : ∀ i, ((g i).map v).sum = a i) :
    ((l.flatMap g).map v).sum = (l.map a).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,h,ih,List.map_cons,List.sum_cons]

theorem outside {g a : α → ℝ} (l : List α) (c : ℝ)
    (h : ∀ i, g i = c * a i) : (l.map g).sum = c * (l.map a).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,h,ih,mul_add]

variable (s : Point) (D : Bank) (u w : ℕ → ℝ)

theorem by_row (l : List Line) :
    ((flatten l).map (amount s D u w)).sum = weighted w (l.map (score s D u)) := by
  unfold flatten weighted
  rw [List.zipIdx_map,List.map_map]
  apply distribute
  rintro ⟨a,i⟩
  simp only [Function.comp_apply,Prod.map,id,List.map_map,score]
  exact outside a (w i) (fun _ => rfl)

theorem by_column (t : Layout) :
    ((restore t).map (amount s D u w)).sum = weighted u (gathered s D t w) := by
  unfold restore gathered weighted
  rw [List.zipIdx_map,List.map_map]
  apply distribute
  rintro ⟨bs,j⟩
  simp only [Function.comp_apply,Prod.map,id]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,
      mul_add]
    congr 1
    unfold charge present
    rw [List.map_map,mul_left_comm,mul_comm (List.sum _)]
    apply outside
    intro i
    simp only [Function.comp_apply,amount,costAt]
    ring

theorem checked_layout {l : List Line} {t : Layout} (e : pack n l = some t) :
    t.cols.size = n ∧ (flatten l).Perm (restore t) := by
  unfold pack at e
  dsimp only at e
  split at e
  · rename_i h; cases e
    refine ⟨h.1,?_⟩
    have eq := of_decide_eq_true h.2
    exact (Sequence.sort_perm _ _).symm.trans (eq.symm ▸ Sequence.sort_perm _ _)
  contradiction

theorem regroup {l : List Line} {t : Layout} (e : pack n l = some t) :
    weighted w (l.map (score s D u)) = weighted u (gathered s D t w) := by
  rw [← by_row,← by_column]
  exact ((checked_layout e).2.map _).sum_eq

end

def active (a : Wire.Area) (z : Region) : Option Layout :=
  (converted a z).bind (pack (width z))

theorem active_ok {t : Layout} (hm : 2 ≤ m) (hr : 3 ≤ r)
    (e : active (Wire.area m r) z = some t) (w : ℕ → ℝ) (f : Key → ℝ) :
    weighted w (program m r z f) = weighted (coordinate m z f)
      (gathered (target (exactInputs m r)) (reversed Gate.bank) t w) := by
  obtain ⟨l,h,g⟩ := Option.bind_eq_some_iff.mp e
  rw [← converted_ok hm hr h f]
  exact regroup _ _ _ _ g

end Erdos1020.Symbolic
end FileSymbolWeights
