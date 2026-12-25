module

public import Vendor.Erdos1020General.MomentShapes

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/MomentSign.lean -/
section FileMomentSign
/-! Separate the row inequalities from the polynomial sign calculation. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains Certificate
variable {z : Region}

abbrev ArrayAt (m : ℕ) (z : Region) := Fin (height (m+1) z) → Fin (width z) → ℝ

/-- This predicate has no reference to the polynomial factors.
It states just the equalities and positive semidefinite inequalities. -/
def RowLaws (m r : ℕ) (z : Region) (a : ArrayAt m z) :=
  ∀ u : Setup ((m+1)*r-1) m r, Admissible u z →
    Feasible 6 (shapes (m+1) z) (scores a (assignment u z))

/-- The arithmetic data are independent of the family. The prefix of six
equality multipliers is unrestricted. All other multipliers have factors. -/
structure SignData (m r : ℕ) (z : Region) (a : ArrayAt m z) where
  R : ℕ
  S : ℕ
  T : ℕ
  x : Fin R → ℝ
  y : Fin S → ℝ
  t : Fin T → ℝ
  mult : Option (Fin R) → Option (Fin S) → Option (Fin T)
  w : Fin (height (m+1) z) → Coeff (Fin R)
  A : Fin (height (m+1) z) → Fin (width z) → Coeff (Fin S)
  eps : ArrayAt m z
  hx : ∀ i, |x i| ≤ 1
  ht : ∀ i, |t i| ≤ 1
  hm : compatible mult x y t
  ha : ∀ i j, |a i j - (A i j).val y| ≤ eps i j
  factors : Factored (readAt fun i => (w i).val x) 6 (shapes (m+1) z)
  caps : CheckedCaps m r z
  test : accepted (constIdx z) (varIdx z) (Floor (m+1) r z) (majorant (m+1) r z) w A eps mult

theorem SignData.refute {a : ArrayAt m z} (d : SignData m r z a)
    (h : RowLaws m r z a) {u : Setup ((m+1)*r-1) m r} (t : Admissible u z) : False :=
  Certificate.sound (separate z) (special u z).1 t.floor (absolute t.toMeets)
    d.hx d.ht d.hm d.ha d.test (factor_value (rows _ z) (h u t) d.factors)

def Signed (z : Region) (k r : ℕ) : Prop :=
  ∃ a : ArrayAt (k-1) z, RowLaws (k-1) r z a ∧ Nonempty (SignData (k-1) r z a)

theorem Signed.excludes (h : Signed z (m+1) r) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (prev : Previous m r) (pop : n = (m+1)*r-1) (o : Obstruction (m+1) r G H) :
    ¬ InRegion (m+1) r (coordinates (m+1) r G H) z := by
  subst n
  intro v
  obtain ⟨a,e,⟨d⟩⟩ := h
  obtain ⟨u,hu,_,_⟩ := realize hm hr rfl prev o v d.caps
  exact d.refute e hu

/-- Both atlases use the same seven systems. -/
structure Packet : Prop where
  main : ∀ z, Claims (Signed z) (plan z)
  three : ∀ z, ThreeClaims (Signed z 3) (Domains.tri z)

theorem Packet.all (w : Packet) (k r : ℕ) (hk : 3 ≤ k) (hr : 3 ≤ r) (z : Region) :
    Signed z k r := by
  rcases hk.eq_or_lt with rfl|u
  · exact tri_complete (P := fun t => Signed t 3) w.three z r hr
  exact Domains.complete (P := Signed) w.main z k r u hr

theorem Packet.no_loss (w : Packet) (hm : 2 ≤ m) (hr : 3 ≤ r) (s : Previous m r) :
    Excludes (m+1) r := by
  intro G H o
  obtain ⟨z,hz⟩ := (in_window hm hr rfl o s).some
  exact (w.all _ _ (by omega) hr z).excludes hm hr s rfl o hz

theorem Packet.base (w : Packet) (r : ℕ) (hr : 2 ≤ r) : LSStatement 3 r := by
  induction r,hr using Nat.le_induction with
  | base => exact ls_graph 3 (by decide)
  | succ r hr ih =>
    have u : 2 ≤ 3 := by decide
    have v : 2 ≤ r+1 := by omega
    have ex := w.no_loss le_rfl (show 3 ≤ r+1 by omega) (Previous.pair (by omega) ih)
    exact ((excludes_iff u v).mp ex).chord u v

theorem Packet.conclusion (w : Packet) : AnalyticInput := by
  intro k r hk hr smaller
  rcases hk.eq_or_lt with rfl | hi
  · exact w.no_loss le_rfl hr (Previous.pair hr (w.base _ (by omega)))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact w.no_loss (by omega) hr (Previous.major (by omega) smaller)

theorem Packet.sizes (w : Packet) (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  w.conclusion.sizes n r k hr hk

theorem Packet.equality (w : Packet) {k : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  w.conclusion.equality hk hr pop

end Erdos1020.Slice.Traces.Moments
end
end FileMomentSign

/- Erdos1020General/RuleSplit.lean -/
section FileRuleSplit
/-! Expanding the product of power sums when a single label is inserted. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

abbrev Parts := List ℕ × List ℕ

def divide : List ℕ → List Parts
  | [] => [([],[])]
  | a :: xs => (divide xs).map (fun p => (a :: p.1,p.2)) ++
    (divide xs).map (fun p => (p.1,a :: p.2))

theorem total_append {α : Type*} (p q : List α) (f : α → ℝ) :
    Sampling.total (p++q) f = Sampling.total p f + Sampling.total q f := by simp [Sampling.total]

theorem total_add {α : Type*} (p : List α) (f g : α → ℝ) :
    Sampling.total p (fun a => f a + g a) = Sampling.total p f + Sampling.total p g := by
  induction p with
  | nil => simp
  | cons a t ih => rw [total_cons,ih,total_cons,total_cons]; ring

theorem total_joint {α : Type*} (p : List α) (r : ℕ) (f : α → Row n → Row n → ℝ) :
    JointAvg r (fun X Y => Sampling.total p fun a => f a X Y) =
      Sampling.total p fun a => JointAvg r (f a) := by
  induction p with
  | nil => simp [JointAvg,avg]
  | cons a t ih => simp only [total_cons,JointAvg.add,ih]

theorem mono_cons (c : Fin n → ℝ) (p : List ℕ) (d : ℕ) (X : Row n) :
    monomial c (d::p) X = power c d X * monomial c p X := by simp [monomial]

theorem mono_append (c : Fin n → ℝ) (p q : List ℕ) (X : Row n) :
    monomial c (p++q) X = monomial c p X * monomial c q X := by simp [monomial]

theorem mono_perm (c : Fin n → ℝ) {p q : List ℕ} (h : p.Perm q) (X : Row n) :
    monomial c p X = monomial c q X := (h.map _).prod_eq

theorem power_change (c : Fin n → ℝ) {X Y : Row n} (hr : 1 ≤ r)
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) (j : ℕ) :
    power c j X = power c j Y + diff c X Y ^ j := by
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hy
  have t : (X \ Y).card = 1 := by
    rw [card_sdiff_of_subset le,(mem_powersetCard.mp hx).2,sz]; omega
  obtain ⟨i,hi⟩ := card_eq_one.mp t
  have v : insert i Y = X := by rw [← singleton_union,← hi,sdiff_union_of_subset le]
  have no : i ∉ Y := (mem_sdiff.mp (show i ∈ X \ Y by rw [hi]; simp)).2
  rw [← v,power_insert no,diff,lin,sum_insert no,lin]
  ring

theorem mono_change (c : Fin n → ℝ) {X Y : Row n} (hr : 1 ≤ r)
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) (p : List ℕ) :
    monomial c p X =
      Sampling.total (divide p) fun a => monomial c a.1 Y * diff c X Y ^ a.2.sum := by
  induction p with
  | nil => simp [monomial,divide]
  | cons j p ih =>
    rw [mono_cons,power_change c hr hx hy,ih,add_mul,total_scale,total_scale,divide,
      total_append,total_map,total_map]
    simp only [mono_cons,List.sum_cons,pow_add,mul_assoc]
    congr 1
    refine total_congr _ fun a _ => ?_
    ring

theorem joint_change (c : Fin n → ℝ) (hr : 1 ≤ r) (p : List ℕ) (j : ℕ)
    (w : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => w X Y * (monomial c p X * diff c X Y ^ j)) =
      Sampling.total (divide p) fun a =>
        JointAvg r (fun X Y => w X Y * (monomial c a.1 Y * diff c X Y ^ (j+a.2.sum))) := by
  rw [← total_joint]
  refine JointAvg.congr fun X hx Y hy => ?_
  rw [mono_change c hr hx hy,mul_comm _ (diff c X Y ^ j),total_scale,total_scale]
  refine total_congr _ fun a _ => ?_
  rw [pow_add]
  ring

theorem empty_branch (p : List ℕ) (f : List ℕ → ℝ) :
    Sampling.total (divide p) (fun a => if a.2 = [] then f a.1 else 0) = f p := by
  induction p generalizing f with
  | nil => simp [divide]
  | cons j p ih =>
    rw [divide,total_append,total_map,total_map,ih (fun u => f (j::u))]
    simp [Sampling.total]

end Erdos1020.Slice.Traces.Moments
end
end FileRuleSplit

/- Erdos1020General/RuleBook.lean -/
section FileRuleBook
/-! Unreduced moment coordinates. The mixed correlation is eliminated by the joint list. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

structure Book (n m r : ℕ) where
  get : Key → ℝ
  kernel : List ℕ → ℕ → ℝ

def Setup.book (u : Setup n m r) : Book n m r :=
  ⟨Key.value u,fun p j => mixed m r u.G u.H (fun Y => u.H Y * monomial u.c p Y)
    (fun i => u.c i^j)⟩

namespace Book
variable (v : Book n m r)

def S (j : ℕ) := v.get (.power j)
def mark (j : ℕ) := v.get (.top j)
def raw (a : Tag) (p : List ℕ) := v.get (.moment a (.raw p))
def field (a : Tag) (b : Charge) (p : List ℕ) := v.get (.moment a (.field b p))
def square (a : Tag) (b d : Charge) := v.get (.moment a (.square b d))
def bin (a : Tag) (i j : ℕ) (s : Sample) := v.get (.bin a i j s)
def e := v.get .e
def energy := v.get .v
def g := upWeight (m+1) r + lowWeight (m+1) r * v.e
def h := upWeight (m+1) r * (1-v.e)
def mu := upWeight m r + (lowWeight m r - lowWeight (m+1) r) * (1-v.e)
def offset := -(lowWeight m r - lowWeight (m+1) r) * (1-v.e) / (rate n r * lowWeight (m+1) r)
def allPower (j : ℕ) := v.S j / kap n r

end Book

theorem read_S (u : Setup n m r) (j : ℕ) :
    u.book.S j = powMass (kap n r) univ u.c j := rfl
theorem read_e (u : Setup n m r) : u.book.e = excess r u.G u.H := rfl
theorem read_energy (u : Setup n m r) : u.book.energy = variance r u.c := rfl

theorem read_raw (u : Setup n m r) (a : Tag) (p : List ℕ) :
    u.book.raw a p = JointAvg r (fun X Y =>
      a.value m r u.G u.H X Y * monomial u.c p (a.choose X Y)) := rfl
theorem read_field (u : Setup n m r) (a : Tag) (b : Charge) (p : List ℕ) :
    u.book.field a b p = JointAvg r (fun X Y =>
      a.value m r u.G u.H X Y * (b.value m r u.G u.H X*monomial u.c p (a.choose X Y))) := rfl
theorem read_square (u : Setup n m r) (a : Tag) (b d : Charge) :
    u.book.square a b d = JointAvg r (fun X Y =>
      a.value m r u.G u.H X Y * (b.value m r u.G u.H X*d.value m r u.G u.H X)) := rfl

theorem read_kernel (u : Setup n m r) (p : List ℕ) (j : ℕ) :
    u.book.kernel p j = mixed m r u.G u.H (fun Y => u.H Y * monomial u.c p Y)
      (fun i => u.c i^j) := rfl

theorem Admissible.read_all (h : Admissible u z) (j : ℕ) :
    u.book.allPower j = power u.c j univ := by
  rw [Book.allPower,read_S,powMass,mul_div_cancel_left₀ _ h.frame.kap_pos.ne']
  rfl

theorem Admissible.read_g (h : Admissible u z) : u.book.g = mean r (ind u.G) :=
  h.line.densities.1.symm
theorem Admissible.read_h (h : Admissible u z) : u.book.h = mean (r-1) u.H :=
  h.line.densities.2.symm
theorem Admissible.read_mu (h : Admissible u z) : u.book.mu = mean r (upperTest m r u.G u.H) := by
  rw [h.line.test_average h.frame.within.le,Book.mu,read_e]
theorem Admissible.read_offset (h : Admissible u z) :
    u.book.offset = avgSlack m r u.G u.H :=
  (h.line.slack_mean h.frame.within.le).symm

theorem h_raw (u : Setup n m r) (p : List ℕ) (hn : r ≤ n) :
    u.book.raw .h p = mean (r-1) (fun Y => u.H Y * monomial u.c p Y) :=
  JointAvg.lower hn (fun Y => u.H Y * monomial u.c p Y)

theorem h_raw' (u : Setup n m r) (p : List ℕ) :
    u.book.raw .h p = JointAvg r (fun _ Y => u.H Y * monomial u.c p Y) := rfl
theorem h_field (u : Setup n m r) (p : List ℕ) :
    u.book.field .h .U p = JointAvg r (fun X Y => u.H Y *
      (slack m r u.G u.H X * monomial u.c p Y)) := rfl
theorem w_field (u : Setup n m r) (p : List ℕ) :
    u.book.field .w .U p = JointAvg r (fun X Y => u.H Y *
      (slack m r u.G u.H X * monomial u.c p X)) := rfl

end Erdos1020.Slice.Traces.Moments
end
end FileRuleBook

/- Erdos1020General/RuleSpare.lean -/
section FileRuleSpare
/-! The normalized deletion moment with and without the slack field. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Setup.factor (u : Setup n m r) (priced : Bool) (X : Row n) :=
  if priced then slack m r u.G u.H X else 1

def Setup.slot (u : Setup n m r) (priced : Bool) (p : List ℕ) (j : ℕ) :=
  JointAvg r (fun X Y => (u.H Y * u.factor priced X) * (monomial u.c p Y * diff u.c X Y ^ j))

def Book.insertField (v : Book n m r) (p : List ℕ) (j : ℕ) :=
  (v.allPower j * v.field .h .U p - v.field .h .U (j::p) -
    v.raw .h p * (v.offset * inflation n r * v.S j - v.S (j+1) / rate n r) +
    v.kernel p j) / ((m:ℝ)-1)

def Book.insertRaw (v : Book n m r) (p : List ℕ) (j : ℕ) :=
  (v.allPower j * v.raw .h p - v.raw .h (j::p)) / (m:ℝ)

theorem read_field_diff (u : Setup n m r) (p : List ℕ) (j : ℕ) :
    power u.c j univ * u.book.field .h .U p - u.book.field .h .U (j::p) =
      JointAvg r (fun X Y => u.H Y * monomial u.c p Y *
        (power u.c j univ - power u.c j Y) * slack m r u.G u.H X) := by
  rw [h_field,h_field,← JointAvg.scale,← JointAvg.sub]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [mono_cons]
  ring

theorem read_diff_slot (hr : 1 ≤ r) (u : Setup n m r) (p : List ℕ) (j : ℕ) :
    u.slot true p j = JointAvg r (fun X Y => u.H Y * monomial u.c p Y *
      (power u.c j X - power u.c j Y) * slack m r u.G u.H X) := by
  refine JointAvg.congr fun X hx Y hy => ?_
  rw [power_change u.c hr hx hy]
  simp only [Setup.factor,↓reduceIte]
  ring

theorem Admissible.insert_field (h : Admissible u z) (p : List ℕ) (j : ℕ) :
    u.book.insertField p j = r * u.slot true p j := by
  have hm := h.frame.hm
  have hr := h.frame.hr
  have l : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  rw [Book.insertField,h.read_all,read_field_diff,h_raw _ _ h.frame.within.le,
    h.read_offset,read_kernel,read_diff_slot (by omega),div_eq_iff (sub_pos.mpr l).ne',
    mul_comm _ ((m:ℝ)-1),← mul_assoc,← spare_count hm (by omega) h.frame.ground]
  have e := contraction (k := m) (G := u.G) (H := u.H) (by omega : 2 ≤ r)
    h.frame.room_all (fun i => u.c i^j) (fun Y => u.H Y * monomial u.c p Y)
  have f : inflation n r * u.book.S j = (r:ℝ)/n * power u.c j univ := by
    rw [read_S,powMass,← mul_assoc,inflate_kap (by omega) h.frame.within]
    rfl
  rw [mul_assoc (avgSlack _ _ _ _),f,← mul_assoc (avgSlack _ _ _ _),read_S,powMass]
  simp only [pow_succ]
  exact e.symm

theorem Admissible.insert_raw (h : Admissible u z) (p : List ℕ) (j : ℕ) :
    u.book.insertRaw p j = r * u.slot false p j := by
  have hm := h.frame.hm
  have hr := h.frame.hr
  have hn := h.frame.within
  have pop := h.frame.ground
  rw [Book.insertRaw,h.read_all,h_raw _ _ hn.le,h_raw _ _ hn.le,
    div_eq_iff (by positivity : (m:ℝ) ≠ 0),mul_comm _ (m:ℝ),← mul_assoc,
    Setup.slot,JointAvg,space,inside_pair (by omega : 1 ≤ r) (by simpa using hn.le)]
  unfold mean space
  rw [← avg_mul_left,← avg_sub,← avg_mul_left]
  refine avg_congr fun Y hy => ?_
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hy
  have card : (univ \ Y).card = m*r := by
    rw [card_sdiff_of_subset le,sz,card_univ,Fintype.card_fin]
    rw [Nat.succ_mul] at pop
    omega
  have off (i) (hi : i ∈ (univ \ Y)) : diff u.c (insert i Y) Y = u.c i := by
    rw [diff,lin,sum_insert (mem_sdiff.mp hi).2,lin]; ring
  simp only [Setup.factor,Bool.false_eq_true,↓reduceIte,mul_one,avg_mul_left,mono_cons]
  rw [avg_congr (fun i hi => congrArg (· ^ j) (off i hi))]
  change _ = _ * (_ * (_ * (power u.c j (univ \ Y) / ((univ \ Y).card:ℝ))))
  rw [power_diff le,card,Nat.cast_mul]
  field_simp

end Erdos1020.Slice.Traces.Moments
end
end FileRuleSpare

/- Erdos1020General/RuleInsertion.lean -/
section FileRuleInsertion
/-! The six equality rows. Keep every choice of repeated factors in the product. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Setup.removed (u : Setup n m r) (priced : Bool) (p : List ℕ) (j : ℕ) :=
  JointAvg r (fun X Y => (u.H Y * u.factor priced X) * (monomial u.c p X * diff u.c X Y ^ j))

theorem remove_sum (u : Setup n m r) (hr : 1 ≤ r) (priced : Bool) (p : List ℕ) (j : ℕ) :
    u.removed priced p j =
      Sampling.total (divide p) fun a => u.slot priced a.1 (j+a.2.sum) :=
  joint_change u.c hr p j (fun X Y => u.H Y * u.factor priced X)

theorem no_price (u : Setup n m r) (p : List ℕ) :
    u.book.raw .w p = u.removed false p 0 := by
  simp only [read_raw,Tag.value,Tag.choose,Tag.lower,Setup.removed,Setup.factor,Bool.false_eq_true,
    ↓reduceIte,pow_zero,mul_one]

theorem priced_row (u : Setup n m r) (p : List ℕ) :
    u.book.field .w .U p = u.removed true p 0 := by
  rw [w_field]
  refine JointAvg.congr fun X _ Y _ => ?_
  simp only [Setup.factor,↓reduceIte,pow_zero,mul_one,mul_assoc]

theorem priced_face (u : Setup n m r) (p : List ℕ) :
    u.book.field .h .U p = u.slot true p 0 := by
  rw [h_field]
  refine JointAvg.congr fun X _ Y _ => ?_
  simp only [Setup.factor,↓reduceIte,pow_zero,mul_one,mul_assoc]

def Book.restored (v : Book n m r) (p : List ℕ) :=
  Sampling.total (divide p) fun a =>
    if a.2 = [] then 0 else v.insertField a.1 a.2.sum

def Book.equation (v : Book n m r) (p : List ℕ) :=
  v.field .w .U p - v.field .h .U p - 1/(r:ℝ) * v.restored p

theorem Admissible.reinstate (h : Admissible u z) (p : List ℕ) :
    u.book.field .w .U p = u.book.field .h .U p + 1/(r:ℝ) * u.book.restored p := by
  have hr := h.frame.hr
  rw [priced_row,remove_sum _ (by omega),Book.restored,
    ← empty_branch p (u.book.field .h .U),total_scale,← total_add]
  refine total_congr _ fun a _ => ?_
  rw [zero_add]
  by_cases e : a.2 = []
  · rw [e,ite_eq_left rfl,ite_eq_left rfl,priced_face,List.sum_nil,mul_zero,add_zero]
  rw [ite_eq_right e,ite_eq_right e,h.insert_field,zero_add]
  field_simp

theorem Admissible.equation (h : Admissible u z) (p : List ℕ) :
    u.book.equation p = 0 := by
  rw [Book.equation,h.reinstate]
  ring

def tests : Fin 6 → List ℕ := ![[1],[1,1],[1,1,1],[1,2],[2],[3]]

theorem Admissible.equations (h : Admissible u z) (i : Fin 6) :
    u.book.equation (tests i) = 0 := h.equation _

def Book.deletion (v : Book n m r) (priced : Bool) (p : List ℕ) (j : ℕ) :=
  if j = 0 then (if priced then v.field .w .U p else v.raw .w p)
  else Sampling.total (divide p) (fun a =>
    if priced then v.insertField a.1 (j+a.2.sum) else v.insertRaw a.1 (j+a.2.sum))

theorem Admissible.deletion (h : Admissible u z) (priced : Bool) (p : List ℕ) (j : ℕ) :
    u.book.deletion priced p j = (if j=0 then (1:ℝ) else r) * u.removed priced p j := by
  have hr := h.frame.hr
  rw [Book.deletion]
  by_cases e : j = 0
  · subst j
    cases priced <;> simp only [Bool.false_eq_true,↓reduceIte,one_mul,no_price,priced_row]
  rw [ite_eq_right e,ite_eq_right e,remove_sum _ (by omega),total_scale]
  refine total_congr _ fun a _ => ?_
  cases priced
  · exact h.insert_raw _ _
  exact h.insert_field _ _

end Erdos1020.Slice.Traces.Moments
end
end FileRuleInsertion

/- Erdos1020General/RuleDifference.lean -/
section FileRuleDifference
/-! An alternating monomial sum in the deleted label and a second label of the upper row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.difference (v : Book n m r) (priced : Bool) (p : List ℕ) (i j : ℕ) :=
  if j = 0 then v.deletion priced (i::p) 0 - v.deletion priced p i
  else 1/(r:ℝ) * (v.deletion priced (i::p) j - v.deletion priced (j::p) i)

def cross (i j : ℕ) (a b : ℝ) := b^i*a^j-b^j*a^i

def Setup.flow (u : Setup n m r) (priced : Bool) (p : List ℕ) (Q : ℝ → ℝ → ℝ) :=
  JointAvg r (fun X Y => u.H Y * u.factor priced X *
    (monomial u.c p X * ∑ j ∈ X, Q (diff u.c X Y) (u.c j)))

theorem flow_change (u : Setup n m r) (priced : Bool) (p : List ℕ) (i j : ℕ) :
    u.flow priced p (cross i j) =
      u.removed priced (i::p) j - u.removed priced (j::p) i := by
  rw [Setup.flow,Setup.removed,Setup.removed,← JointAvg.sub]
  refine JointAvg.congr fun X _ Y _ => ?_
  simp only [mono_cons,cross,sum_sub_distrib,← sum_mul,power]
  ring

theorem no_power (u : Setup n m r) (priced : Bool) (p : List ℕ) (i : ℕ) :
    u.removed priced (0::p) i = r * u.removed priced p i := by
  rw [Setup.removed,Setup.removed,← JointAvg.scale]
  refine JointAvg.congr fun X hx Y _ => ?_
  simp only [mono_cons,power,pow_zero,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hx).2]
  ring

theorem Admissible.difference (h : Admissible u z) (priced : Bool) (p : List ℕ)
    (i j : ℕ) (hi : i ≠ 0) :
    u.book.difference priced p i j = u.flow priced p (cross i j) := by
  have hr := h.frame.hr
  rw [Book.difference,flow_change]
  by_cases e : j = 0
  · subst j
    rw [ite_eq_left rfl,h.deletion,h.deletion,no_power,ite_eq_left rfl,ite_eq_right hi,one_mul]
  rw [ite_eq_right e,h.deletion,h.deletion,ite_eq_right e,ite_eq_right hi,← mul_sub]
  field_simp

theorem flow_add (u : Setup n m r) (t : Bool) (p : List ℕ) (f g : ℝ → ℝ → ℝ) :
    u.flow t p f + u.flow t p g = u.flow t p (fun a b => f a b + g a b) := by
  simp only [Setup.flow,sum_add_distrib,mul_add,JointAvg.add]

theorem flow_sub (u : Setup n m r) (t : Bool) (p : List ℕ) (f g : ℝ → ℝ → ℝ) :
    u.flow t p f - u.flow t p g = u.flow t p (fun a b => f a b - g a b) := by
  simp only [Setup.flow,sum_sub_distrib,mul_sub,JointAvg.sub]

theorem flow_scale (u : Setup n m r) (t : Bool) (p : List ℕ) (f : ℝ → ℝ → ℝ) (s : ℝ) :
    s * u.flow t p f = u.flow t p (fun a b => s * f a b) := by
  rw [Setup.flow,Setup.flow,← JointAvg.scale]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [← mul_sum]
  ring

theorem flow_pair (u : Setup n m r) (t : Bool) (p : List ℕ) (hr : 1 ≤ r)
    (q : ℝ → ℝ → ℝ) :
    u.flow t p (fun a b => (b-a)*q a b) = avg (space r (Fin n)) fun X =>
      (∑ i ∈ X, ∑ j ∈ X, u.factor t X * flux u.H u.c X i j *
        (monomial u.c p X * q (u.c i) (u.c j))) / r := by
  refine avg_congr fun X hx => ?_
  rw [delete_avg hr (mem_powersetCard.mp hx).2]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [diff_erase _ hi,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [flux]
  ring

end Erdos1020.Slice.Traces.Moments
end
end FileRuleDifference

/- Erdos1020General/RuleFactor.lean -/
section FileRuleFactor
/-! All seven polynomial multipliers on the boundary, before and after expansion. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

inductive Edge where
  | one | sum | sumSq | gapSq | high | low | mix
  deriving DecidableEq, Repr

def Edge.eval (C J a b : ℝ) : Edge → ℝ
  | .one => 1
  | .sum => a+b
  | .sumSq => (a+b)^2
  | .gapSq => (a-b)^2
  | .high => (C-a)*(C-b)
  | .low => (J+a)*(J+b)
  | .mix => (C-a)*(J+b)+(C-b)*(J+a)

def topCap (n m r : ℕ) (z : Region) :=
  posCap n m r (eLo (m+1) r z) (eHi (m+1) r z)
def baseCap (n m r : ℕ) (z : Region) := negCap n m r (eHi (m+1) r z)

def Book.edge (v : Book n m r) (z : Region) (t : Bool) (p : List ℕ) (k : Edge) :=
  let d := v.difference t p
  let C := topCap n m r z
  let J := baseCap n m r z
  match k with
  | .one => d 1 0
  | .sum => d 2 0
  | .sumSq => d 3 0 + d 2 1
  | .gapSq => d 3 0 - 3*d 2 1
  | .high => C*C*d 1 0 - C*d 2 0 + d 2 1
  | .low => J*J*d 1 0 + J*d 2 0 + d 2 1
  | .mix => 2*J*C*d 1 0 + (C-J)*d 2 0 - 2*d 2 1

theorem Admissible.edge (h : Admissible u z) (t : Bool) (p : List ℕ) (k : Edge) :
    u.book.edge z t p k = u.flow t p
      (fun a b => (b-a)*k.eval (topCap n m r z) (baseCap n m r z) a b) := by
  have a := h.difference t p 1 0 (by decide)
  have b := h.difference t p 2 0 (by decide)
  have c := h.difference t p 3 0 (by decide)
  have d := h.difference t p 2 1 (by decide)
  cases k <;> simp only [Book.edge,a,b,c,d,flow_scale,flow_sub,flow_add]
  all_goals
    apply congrArg (u.flow t p)
    funext x y
    simp only [Edge.eval,cross]
    ring

theorem Admissible.caps (h : Admissible u z) (i : Fin n) :
    -baseCap n m r z ≤ u.c i ∧ u.c i ≤ topCap n m r z := by
  obtain ⟨l,g,_⟩ := box_endpoints h.region
  have a := h.frame.region_caps h.line l g i
  exact ⟨a.1,a.2.1.trans a.2.2⟩

theorem Edge.symm (k : Edge) (C J a b : ℝ) : k.eval C J a b = k.eval C J b a := by
  cases k <;> simp only [eval] <;> ring

def Edge.allowed : Edge → Prop
  | .sum => False
  | _ => True

theorem Edge.nonneg (k : Edge) (hk : k.allowed) {C J a b : ℝ} (ha : -J ≤ a ∧ a ≤ C)
    (hb : -J ≤ b ∧ b ≤ C) : 0 ≤ k.eval C J a b := by
  have x := sub_nonneg.mpr ha.2
  have y := sub_nonneg.mpr hb.2
  have v := neg_le_iff_add_nonneg'.mp ha.1
  have w := neg_le_iff_add_nonneg'.mp hb.1
  cases k with
  | sum => exact False.elim hk
  | high => exact mul_nonneg x y
  | low => exact mul_nonneg v w
  | mix => exact add_nonneg (mul_nonneg x w) (mul_nonneg y v)
  | one => exact zero_le_one
  | gapSq | sumSq => exact sq_nonneg _

def Edge.kernel (k : Edge) (u : Setup n m r) (z : Region) : Kernel n :=
  fun _ i j => k.eval (topCap n m r z) (baseCap n m r z) (u.c i) (u.c j)

theorem Admissible.edge_sign (h : Admissible u z) {ι : Type*} [Fintype ι]
    (k : Edge) (hk : k.allowed) (t : Bool) (F : ι → Kernel n) (sym : ∀ i, Sym (F i)) :
    Positive (boundary r u.H u.c (u.factor t) (k.kernel u z) F) := by
  have hr := h.frame.hr
  have g := h.line.boundary_test h.frame.hm (by omega) h.frame.ground h.previous.rows F
  have s : Boundary r u.H u.c (u.factor t) F := by
    cases t
    · exact g.2
    exact g.1
  exact s (k.kernel u z) (fun _ i j => k.symm _ _ _ _)
    (fun _ i j => k.nonneg hk (h.caps i) (h.caps j)) sym

end Erdos1020.Slice.Traces.Moments
end
end FileRuleFactor

/- Erdos1020General/RuleBoundary.lean -/
section FileRuleBoundary
/-! The pair sum may occur as a feature even when it cannot weight a positive measure. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

abbrev Probe := Bool × List ℕ

def unpricedList : Fin 6 → Probe :=
  ![(false,[]),(false,[1]),(true,[]),(false,[2]),(false,[1,1]),(true,[1])]
def pricedList : Fin 3 → Probe := ![(false,[]),(false,[1]),(true,[])]
def extraList : Fin 2 → List ℕ := ![[],[1]]
def capList : Fin 4 → Edge := ![.gapSq,.high,.low,.mix]

def edgeType : Bool → Bool → Edge
  | false, false => .one
  | true, true => .sumSq
  | _, _ => .sum

def features (u : Setup n m r) (s : Probe) : Kernel n :=
  fun X i j => monomial u.c s.2 X * if s.1 then u.c i + u.c j else 1

theorem features_sym (u : Setup n m r) (s : Probe) : Sym (features u s) := by
  intro X i j
  simp only [features,add_comm (u.c i)]

theorem cap_allowed (i : Fin 4) : (capList i).allowed := by
  fin_cases i <;> trivial

theorem Admissible.feature_entry (h : Admissible u z) (t : Bool) (x y : Probe) :
    u.book.edge z t (x.2++y.2) (edgeType x.1 y.1) =
      avg (space r (Fin n)) fun X =>
        (∑ i ∈ X, ∑ j ∈ X, u.factor t X * flux u.H u.c X i j *
          Edge.one.kernel u z X i j * (features u x X i j * features u y X i j)) / r := by
  have hr := h.frame.hr
  rw [h.edge,flow_pair _ _ _ (by omega)]
  refine avg_congr fun X _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mono_append]
  rcases x with ⟨a,p⟩
  rcases y with ⟨b,q⟩
  cases a <;> cases b <;>
    simp only [edgeType,features,Edge.eval,Edge.kernel,Bool.false_eq_true,↓reduceIte] <;> ring

theorem Admissible.cap_entry (h : Admissible u z) (t : Bool) (x y : List ℕ) (k : Edge) :
    u.book.edge z t (x++y) k =
      avg (space r (Fin n)) fun X =>
        (∑ i ∈ X, ∑ j ∈ X, u.factor t X * flux u.H u.c X i j *
          k.kernel u z X i j * (monomial u.c x X * monomial u.c y X)) / r := by
  have hr := h.frame.hr
  rw [h.edge,flow_pair _ _ _ (by omega)]
  refine avg_congr fun X _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mono_append,Edge.kernel]
  ring

variable {ι : Type*} [Fintype ι]

def Book.featureMatrix (v : Book n m r) (z : Region) (t : Bool) (F : ι → Probe) (i j : ι) :=
  v.edge z t ((F i).2++(F j).2) (edgeType (F i).1 (F j).1)

def Book.capMatrix (v : Book n m r) (z : Region) (t : Bool) (k : Edge)
    (F : ι → List ℕ) (i j : ι) := v.edge z t (F i++F j) k

theorem Admissible.feature_matrix (h : Admissible u z) (t : Bool) (F : ι → Probe) :
    Positive (u.book.featureMatrix z t F) := by
  have a := h.edge_sign .one trivial t (fun i => features u (F i))
    (fun i => features_sym _ _)
  unfold Book.featureMatrix
  simp_rw [h.feature_entry]
  exact a

theorem Admissible.cap_matrix (h : Admissible u z) (t : Bool) (k : Edge)
    (hk : k.allowed) (F : ι → List ℕ) : Positive (u.book.capMatrix z t k F) := by
  have a := h.edge_sign k hk t (fun i X _ _ => monomial u.c (F i) X) (fun _ _ _ _ => rfl)
  unfold Book.capMatrix
  simp_rw [h.cap_entry]
  exact a

theorem Admissible.cap_scalar (h : Admissible u z) (k : Edge) (hk : k.allowed) :
    0 ≤ u.book.edge z true [] k := by
  have a := h.cap_matrix true k hk (fun _ : Fin 1 => []) (fun _ => 1)
  simpa [form,Book.capMatrix] using a

theorem Admissible.boundaries (h : Admissible u z) :
    Positive (u.book.featureMatrix z false unpricedList) ∧
    (∀ i, Positive (u.book.capMatrix z false (capList i) extraList)) ∧
    Positive (u.book.featureMatrix z true pricedList) ∧
    ∀ i, 0 ≤ u.book.edge z true [] (capList i) :=
  ⟨h.feature_matrix _ _,fun i => h.cap_matrix _ _ (cap_allowed i) _,
    h.feature_matrix _ _,fun i => h.cap_scalar _ (cap_allowed i)⟩

end Erdos1020.Slice.Traces.Moments
end
end FileRuleBoundary

/- Erdos1020General/RuleObserve.lean -/
section FileRuleObserve
/-! Recover each conditional feature and its two field moments from the deletion law. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Setup.row (u : Setup n m r) (a : Tag) (p : List ℕ) (X : Row n) :=
  let f := monomial u.c p
  match a with
  | .p => f X
  | .o => nested (r-1) f X
  | .g => ind u.G X * f X
  | .w => nested (r-1) u.H X * f X
  | .t => upperTest m r u.G u.H X * f X
  | .v => (ind u.G X - nested (r-1) u.H X) * f X
  | .d => (1 - ind u.G X) * f X
  | .h => nested (r-1) (fun Y => u.H Y * f Y) X
  | .q => nested (r-1) (fun Y => (1-u.H Y) * f Y) X

theorem row_avg (u : Setup n m r) (a : Tag) (p : List ℕ) {X : Row n}
    (hx : X ∈ space r (Fin n)) :
    avg (layer (r-1) X) (fun Y => a.value m r u.G u.H X Y * monomial u.c p (a.choose X Y)) =
      u.row a p X := by
  have ne := powersetCard_nonempty.mpr (show r-1 ≤ X.card by
    rw [(mem_powersetCard.mp hx).2]; omega)
  cases a <;> simp only [Tag.value,Tag.lower,Tag.choose,Bool.false_eq_true,↓reduceIte,
    Setup.row,Score,upperTest,blend,nested,avg_mul_right,avg_const ne,
    avg_sub,avg_add,avg_mul_left,one_mul]

theorem row_mean (u : Setup n m r) (a : Tag) (p : List ℕ) :
    u.book.raw a p = mean r (u.row a p) :=
  avg_congr fun _ hx => row_avg u a p hx

theorem row_product (u : Setup n m r) (a : Tag) (p : List ℕ) (f : Row n → ℝ) :
    JointAvg r (fun X Y => a.value m r u.G u.H X Y *
      (f X * monomial u.c p (a.choose X Y))) = ip r f (u.row a p) := by
  refine avg_congr fun X hx => ?_
  rw [← row_avg _ _ _ hx,← avg_mul_left]
  exact avg_congr fun _ _ => mul_left_comm _ _ _

theorem row_field (u : Setup n m r) (a : Tag) (b : Charge) (p : List ℕ) :
    u.book.field a b p = ip r (b.value m r u.G u.H) (u.row a p) := row_product u a p _

theorem row_square (u : Setup n m r) (a : Tag) (b d : Charge) :
    u.book.square a b d = ip r (fun X => b.value m r u.G u.H X * d.value m r u.G u.H X)
      (u.row a []) := by
  rw [← row_product _ _ _ _,read_square]
  simp [monomial]

def Mode.tag : Mode → Tag
  | .plain => .p
  | .hit => .h
  | .tested => .t

def coded (i : Fin 12) := (code i).1.tag

theorem code_row (u : Setup n m r) (i : Fin 12) :
    u.row (coded i) (code i).2 = jointRows m r u.G u.H i := by
  rw [jointRows,← code_eq,coded]
  change _ = ((code i).1.toDirection (monomial u.c (code i).2)).onRow m r u.G u.H
  cases (code i).1 <;> rfl

theorem code_mean (u : Setup n m r) (i : Fin 12) :
    u.book.raw (coded i) (code i).2 = mean r (jointRows m r u.G u.H i) := by
  rw [row_mean,code_row]

theorem code_field (u : Setup n m r) (i : Fin 12) (b : Charge) :
    u.book.field (coded i) b (code i).2 =
      ip r (b.value m r u.G u.H) (jointRows m r u.G u.H i) := by
  rw [row_field,code_row]

theorem mono_single (c : Fin n → ℝ) (j : ℕ) :
    monomial c [j] = power c j := by ext; simp [monomial]

theorem row_one (u : Setup n m r) :
    u.row .p [] = (fun _ => 1) ∧ u.row .g [] = ind u.G ∧
    u.row .w [] = nested (r-1) u.H ∧ u.row .t [] = upperTest m r u.G u.H := by
  simp [funext_iff,Setup.row,monomial]

theorem row_hit_pow (u : Setup n m r) (p : List ℕ) :
    u.row .h p = nested (r-1) (fun Y => u.H Y * monomial u.c p Y) := rfl

end Erdos1020.Slice.Traces.Moments
end
end FileRuleObserve

/- Erdos1020General/RuleMixed.lean -/
section FileRuleMixed
/-! Remove the mixed term by a field product or a joint disjoint correlation. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.move (v : Book n m r) (i j : Fin 12) := v.get (.move (max i j) (min i j))
def Book.first (v : Book n m r) (i j : Fin 12) := v.get (.first (max i j) (min i j))

theorem Admissible.read_move (h : Admissible u z) (i j : Fin 12) :
    u.book.move i j =
      ip r (D r (jointRows m r u.G u.H i)) (jointRows m r u.G u.H j) := by
  have hr := h.frame.hr
  rcases le_total j i with w|w
  · rw [Book.move,max_eq_left w,min_eq_right w]; rfl
  rw [Book.move,max_eq_right w,min_eq_left w,D_symmetric (by omega) h.frame.within]
  rfl

theorem read_first (u : Setup n m r) (i j : Fin 12) :
    u.book.first i j =
      linearGram r (jointRows m r u.G u.H i) (jointRows m r u.G u.H j) := by
  rcases le_total j i with w|w
  · rw [Book.first,max_eq_left w,min_eq_right w]; rfl
  rw [Book.first,max_eq_right w,min_eq_left w]
  exact comm _ _ _

theorem mixed_two (u : Setup n m r) (p : List ℕ) (j : ℕ) :
    u.book.kernel p j = (upWeight m r *
      ip r (secondField r (fun Y => u.H Y * monomial u.c p Y)) (u.row .p [j]) -
      ip r (secondField r (fun Y => u.H Y * monomial u.c p Y)) (u.row .t [j])) /
        lowWeight (m+1) r := by
  rw [read_kernel,mixed]
  congr 1
  unfold ip dot
  rw [← avg_mul_left,← avg_sub]
  refine avg_congr fun X _ => ?_
  simp only [Setup.row,mono_single,power,lin]
  ring

theorem mixed_nil (u : Setup n m r) (j : ℕ) :
    u.book.kernel [] j = (upWeight m r * u.book.field .p .J [j] -
        u.book.field .t .J [j]) / lowWeight (m+1) r := by
  rw [mixed_two,row_field,row_field]
  simp only [Charge.value,monomial,List.map_nil,List.prod_nil,mul_one]

def Book.hitPower (v : Book n m r) (p : List ℕ) (j : ℕ) :=
  v.raw .h (j::p) + 1/(r:ℝ) * v.insertRaw p j

def Book.hitCov (v : Book n m r) (p : List ℕ) (j : ℕ) :=
  v.hitPower p j - v.raw .h p * v.raw .p [j]

theorem Admissible.hit_power (h : Admissible u z) (p : List ℕ) (j : ℕ) :
    u.book.hitPower p j = ip r (u.row .h p) (u.row .p [j]) := by
  have hr := h.frame.hr
  have b : 1/(r:ℝ)*(r:ℝ)=1 := by field_simp
  rw [Book.hitPower,h.insert_raw,← mul_assoc,b,one_mul,h_raw',Setup.slot,← JointAvg.add]
  calc
    _ = JointAvg r (fun X Y => u.H Y * monomial u.c p Y * power u.c j X) := by
      refine JointAvg.congr fun X hx Y hy => ?_
      rw [power_change u.c (by omega) hx hy,mono_cons]
      simp only [Setup.factor,Bool.false_eq_true,↓reduceIte]
      ring
    _ = _ := by
      simp only [JointAvg,avg_mul_right,ip,dot,Setup.row,nested,mono_single]

theorem Admissible.hit_cov (h : Admissible u z) (p : List ℕ) (j : ℕ) :
    u.book.hitCov p j =
      ip r (secondField r (fun Y => u.H Y * monomial u.c p Y)) (u.row .p [j]) := by
  have hr := h.frame.hr
  rw [Book.hitCov,h.hit_power,row_mean,row_mean,second_eq h.frame.within.le,← row_hit_pow]
  have e : u.row .p [j] = lin (fun i => u.c i^j) := by
    change monomial u.c [j] = _
    rw [mono_single]
    rfl
  rw [e,disjoint_lin (by omega) h.frame.room_all]
  rfl

theorem Admissible.mixed_joint (h : Admissible u z)
    (p : List ℕ) (j : ℕ) (a b : Fin 12) (ea : code a = (.hit,p)) (eb : code b = (.tested,[j])) :
    u.book.kernel p j = (upWeight m r * u.book.hitCov p j - u.book.move a b) / lowWeight (m+1) r := by
  rw [mixed_two,h.hit_cov,h.read_move,← code_row,← code_row,coded,ea,coded,eb,
    second_eq h.frame.within.le]
  rfl

end Erdos1020.Slice.Traces.Moments
end
end FileRuleMixed

/- Erdos1020General/RuleRead.lean -/
section FileRuleRead
/-! Identify the mixed terms used by insertion with entries from the twelve directions. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def lowerId : List ℕ → Fin 12
  | [1] => 5
  | [2] => 10
  | [1,1] => 6
  | _ => 4

def upperId : ℕ → Fin 12
  | 1 => 7
  | 2 => 8
  | 3 => 9
  | _ => 3

def paired (p : List ℕ) (j : ℕ) :=
  code (lowerId p) = (.hit,p) ∧ code (upperId j) = (.tested,[j])

instance (p : List ℕ) (j : ℕ) : Decidable (paired p j) := by
  unfold paired; infer_instance

def Book.recover (v : Book n m r) (p : List ℕ) (j : ℕ) :=
  if p=[] then
    (upWeight m r * v.field .p .J [j] - v.field .t .J [j]) / lowWeight (m+1) r
  else if paired p j then
    (upWeight m r * v.hitCov p j - v.move (lowerId p) (upperId j)) / lowWeight (m+1) r
  else v.kernel p j

def Book.splice (v : Book n m r) : Book n m r := ⟨v.get,v.recover⟩

theorem Admissible.recover (h : Admissible u z) (p : List ℕ) (j : ℕ) :
    u.book.recover p j = u.book.kernel p j := by
  rw [Book.recover]
  split
  · subst p
    exact (mixed_nil u j).symm
  split
  · rename_i v
    exact (h.mixed_joint p j _ _ v.1 v.2).symm
  rfl

theorem Admissible.splice (h : Admissible u z) : u.book.splice = u.book := by
  rw [Book.splice,show u.book.recover = u.book.kernel from funext fun p =>
    funext fun j => h.recover p j]

def calls (p : List ℕ) (j : ℕ) :=
  (divide p).all fun a =>
    decide (a.1 = [] ∨ (j=0 ∧ a.2=[]) ∨ paired a.1 (j+a.2.sum))

def checkedDifference (p : List ℕ) (i j : ℕ) :=
  if j = 0 then calls p i else calls (i::p) j && calls (j::p) i

theorem priced_calls :
    (∀ i : Fin 6, calls (tests i) 0 = true) ∧
    (∀ i j : Fin 3,
      let a := pricedList i
      let b := pricedList j
      let p := a.2++b.2
      let x := a.1.toNat+b.1.toNat
      checkedDifference p (1+x) 0 = true ∧ (x=2 → checkedDifference p 2 1 = true)) ∧
    checkedDifference [] 1 0 = true ∧ checkedDifference [] 2 0 = true ∧
    checkedDifference [] 3 0 = true ∧ checkedDifference [] 2 1 = true := by
  decide +kernel

theorem missing_direction : calls [1,1,1] 1 = false ∧ calls [] 4 = true := by
  decide +kernel

end Erdos1020.Slice.Traces.Moments
end
end FileRuleRead

/- Erdos1020General/RulePack.lean -/
section FileRulePack
/-! Packing a list of positive forms in the lower-triangle convention. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

open Certificate
variable {d : ℕ}

structure Sheet where
  dim : ℕ
  cell : Fin dim → Fin dim → ℝ

def Sheet.holds (a : Sheet) := Positive a.cell

def symPart (M : Fin d → Fin d → ℝ) (i j : Fin d) := (M i j + M j i)/2

theorem sym_part (M : Fin d → Fin d → ℝ) (h : Positive M) : Positive (symPart M) := by
  intro v
  have eq : form v v (symPart M) = form v v M := by
    have e : (∑ i, ∑ j, v i*(v j*M j i)) = ∑ i, ∑ j, v i*(v j*M i j) := by
      conv_lhs => rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
    simp only [form,mul_sum,symPart,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,e]
    ring
  rw [eq]
  exact h v

def Sheet.cellAt (a : Sheet) (i j : ℕ) :=
  if hi : i < a.dim then
    if hj : j < a.dim then symPart a.cell ⟨i,hi⟩ ⟨j,hj⟩ else 0
  else 0

def Sheet.sliceRows (a : Sheet) : ℕ → List ℝ
  | 0 => []
  | i+1 => a.sliceRows i ++ List.ofFn (fun j : Fin (i+1) => a.cellAt i j.val)

def Sheet.pack (a : Sheet) := a.sliceRows a.dim

theorem Sheet.slice_size (a : Sheet) (k : ℕ) :
    (a.sliceRows k).length = Certificate.tri k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sliceRows,List.length_append,ih,List.length_ofFn,tri_step]

theorem Sheet.slice_at (a : Sheet) (k i j : ℕ) (h : i < k) (v : j ≤ i) :
    (a.sliceRows k)[Certificate.tri i+j]? = some (a.cellAt i j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sliceRows]
    rcases (show i ≤ k by omega).eq_or_lt with rfl|e
    · rw [List.getElem?_append_right (by rw [slice_size]; omega),slice_size,
        Nat.add_sub_cancel_left,List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
        List.getElem_ofFn]
    have q : Certificate.tri i+j < (a.sliceRows k).length :=
      (List.getElem?_eq_some_iff.mp (ih e)).choose
    rw [List.getElem?_append_left q,ih e]

theorem Sheet.unpack (a : Sheet) (i j : Fin a.dim) :
    a.pack[position i.val j.val]? = some (symPart a.cell i j) := by
  rcases le_total j.val i.val with ge|le
  · rw [pack,position,max_eq_left ge,min_eq_right ge,a.slice_at _ _ _ i.isLt ge]
    simp only [cellAt,i.isLt,j.isLt,↓reduceDIte]
  rw [pack,position,max_eq_right le,min_eq_left le,a.slice_at _ _ _ j.isLt le]
  simp only [cellAt,i.isLt,j.isLt,↓reduceDIte,symPart,add_comm (a.cell j i)]

def package : List Sheet → List ℝ
  | [] => []
  | s::ss => s.pack ++ package ss

theorem package_size (ss : List Sheet) :
    (package ss).length = extent (ss.map Sheet.dim) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [package,List.length_append,Sheet.pack,Sheet.slice_size,ih,
    List.map_cons,extent]

def Align (f : ℕ → ℝ) (o : ℕ) (a : List ℝ) :=
  ∀ i x, a[i]? = some x → f (o+i) = x

theorem Align.split {f : ℕ → ℝ} {o : ℕ} {a b : List ℝ} (h : Align f o (a++b)) :
    Align f o a ∧ Align f (o+a.length) b := by
  constructor
  · intro i x e
    have s := (List.getElem?_eq_some_iff.mp e).choose
    exact h i x (by rw [List.getElem?_append_left s,e])
  intro i x e
  rw [add_assoc]
  exact h _ x (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,e])

theorem valid_pack {ss : List Sheet} {f : ℕ → ℝ} {o : ℕ}
    (h : ∀ s ∈ ss, s.holds) (e : Align f o (package ss)) :
    Certificate.Valid f o (ss.map Sheet.dim) := by
  induction ss generalizing o with
  | nil => trivial
  | cons s ss ih =>
    rw [package] at e
    obtain ⟨a,b⟩ := e.split
    rw [Sheet.pack,Sheet.slice_size] at b
    rw [List.map_cons,Certificate.Valid]
    refine ⟨?_,ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) b⟩
    rw [show matrix f o s.dim = symPart s.cell from funext fun i =>
      funext fun j => a _ _ (s.unpack i j)]
    exact sym_part _ (h s List.mem_cons_self)

end Erdos1020.Slice.Traces.Moments
end
end FileRulePack

/- Erdos1020General/RuleBorder.lean -/
section FileRuleBorder
/-! All equality rows and all boundary matrices as consecutive certificate entries. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.equalities (v : Book n m r) := List.ofFn fun i => v.equation (tests i)

def Book.boundaryScalars (v : Book n m r) (z : Region) :=
  List.ofFn fun i => v.edge z true [] (capList i)

def Book.border (v : Book n m r) (z : Region) : List Sheet :=
  [⟨6,v.featureMatrix z false unpricedList⟩,
   ⟨2,v.capMatrix z false .gapSq extraList⟩,
   ⟨2,v.capMatrix z false .high extraList⟩,
   ⟨2,v.capMatrix z false .low extraList⟩,
   ⟨2,v.capMatrix z false .mix extraList⟩,
   ⟨3,v.featureMatrix z true pricedList⟩]

theorem Admissible.equalities (h : Admissible u z) : ∀ a ∈ u.book.equalities, a = 0 := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact h.equations i

theorem Admissible.boundary_scalars (h : Admissible u z) :
    ∀ a ∈ u.book.boundaryScalars z, 0 ≤ a := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact h.boundaries.2.2.2 i

theorem Admissible.border (h : Admissible u z) :
    ∀ a ∈ u.book.border z, a.holds := by
  simp only [Book.border,List.forall_mem_cons,List.not_mem_nil,false_implies]
  obtain ⟨a,b,c,_⟩ := h.boundaries
  exact ⟨a,b 0,b 1,b 2,b 3,c,fun _ => trivial⟩

def borderRows (n m r : ℕ) (z : Region) (v : Book n m r) : List ℝ :=
  v.splice.equalities ++ v.splice.boundaryScalars z ++ package (v.splice.border z)

theorem sizes_border (n m r : ℕ) (z : Region) (v : Book n m r) :
    (borderRows n m r z v).length = 49 := by
  rw [borderRows,List.length_append,List.length_append,Book.equalities,Book.boundaryScalars,
    List.length_ofFn,List.length_ofFn,package_size]
  change 6+4+Certificate.extent [6,2,2,2,2,3] = 49
  decide +kernel

theorem Admissible.border_rows (h : Admissible u z) {f : ℕ → ℝ}
    (align : Align f 0 (borderRows n m r z u.book)) :
    (∀ i : Fin 6, f i.val = 0) ∧ (∀ i < 4, 0 ≤ f (6+i)) ∧
    Certificate.Valid f 10 [6,2,2,2,2,3] := by
  rw [borderRows,h.splice] at align
  obtain ⟨ab,c⟩ := align.split
  obtain ⟨a,b⟩ := ab.split
  simp only [Book.equalities,Book.boundaryScalars,List.length_append,List.length_ofFn,zero_add] at a b c
  refine ⟨?_,?_,valid_pack h.border c⟩
  · intro i
    have e := a i.val (u.book.equation (tests i)) (by simp only [List.getElem?_ofFn,i.isLt,↓reduceDIte])
    simpa only [zero_add,h.equations] using e
  intro i hi
  have e := b i (u.book.edge z true [] (capList ⟨i,hi⟩)) (by simp only [List.getElem?_ofFn,hi,↓reduceDIte])
  rw [e]
  exact h.boundaries.2.2.2 ⟨i,hi⟩

end Erdos1020.Slice.Traces.Moments
end
end FileRuleBorder

/- Erdos1020General/RuleZones.lean -/
section FileRuleZones
/-! Moment evaluation on the whole slice, the two normalized counts and the remainder. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Sample.expr (u : Setup n m r) (a : Tag) (X Y : Row n) : Sample → ℝ
  | .raw p => monomial u.c p (a.choose X Y)
  | .field t p => t.value m r u.G u.H X * monomial u.c p (a.choose X Y)
  | .square t w => t.value m r u.G u.H X * w.value m r u.G u.H X

theorem read_sample (u : Setup n m r) (a : Tag) (s : Sample) :
    u.book.get (.moment a s) =
      JointAvg r (fun X Y => a.value m r u.G u.H X Y * s.expr u a X Y) := by
  cases s <;> rfl

theorem read_bin (u : Setup n m r) (a : Tag) (d j : ℕ) (s : Sample) :
    u.book.bin a d j s = JointAvg r (fun X Y =>
      zoneWeight (a.rank r) u.M u.T (.fixed d) (a.choose X Y) *
        (a.value m r u.G u.H X Y * (markValue u.M u.c (a.choose X Y)^j*s.expr u a X Y))) := by
  have e : u.book.bin a d j s = JointAvg r (fun X Y =>
      binWeight a m r u.G u.H u.M u.T u.c d j X Y * s.expr u a X Y) := by
    cases s <;> rfl
  rw [e]
  refine JointAvg.congr fun X _ Y _ => ?_
  unfold binWeight
  ring

def Book.part (v : Book n m r) (a : Tag) (t : Zone) (j : ℕ) (s : Sample) : ℝ :=
  match t with
  | .whole => v.get (.moment a s)
  | .fixed d => v.bin a d j s
  | .other =>
      v.get (.moment a s) -
        (if a.lower then lowerFail (m+1) r else failure (m+1) r) * v.bin a 0 0 s -
        (if a.lower then feeLow m r else lowerFail (m+1) r) * v.bin a 1 0 s

def chosen (u : Setup n m r) (t : Zone) (X : Row n) : ℝ :=
  match t with
  | .fixed _ => markValue u.M u.c X
  | _ => 1

theorem Admissible.remainder (h : Admissible u z) (a : Tag) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => zoneWeight (a.rank r) u.M u.T .other (a.choose X Y) * f X Y) =
      JointAvg r f -
        (if a.lower then lowerFail (m+1) r else failure (m+1) r) *
          JointAvg r (fun X Y => zoneWeight (a.rank r) u.M u.T (.fixed 0) (a.choose X Y) * f X Y) -
        (if a.lower then feeLow m r else lowerFail (m+1) r) *
          JointAvg r (fun X Y => zoneWeight (a.rank r) u.M u.T (.fixed 1) (a.choose X Y) * f X Y) := by
  unfold Tag.rank Tag.choose
  cases a.lower
  · simp only [Bool.false_eq_true,↓reduceIte,h.frame.other_upper,h.frame.fixed_upper (Nat.zero_le 1),
      h.frame.fixed_upper le_rfl]
  simp only [↓reduceIte,h.frame.other_lower,h.frame.fixed_lower (Nat.zero_le 1),
    h.frame.fixed_lower le_rfl]

theorem Admissible.read_part (h : Admissible u z) (a : Tag) (t : Zone) (j : ℕ) (s : Sample) :
    u.book.part a t j s = JointAvg r (fun X Y =>
      zoneWeight (a.rank r) u.M u.T t (a.choose X Y) *
        (a.value m r u.G u.H X Y * (chosen u t (a.choose X Y)^j*s.expr u a X Y))) := by
  cases t with
  | whole => simp only [Book.part,read_sample,zoneWeight,chosen,one_pow,one_mul]
  | fixed d => exact read_bin u a d j s
  | other =>
    simp only [Book.part,read_sample,read_bin,chosen,one_pow,one_mul,pow_zero]
    exact (h.remainder a (fun X Y => a.value m r u.G u.H X Y * s.expr u a X Y)).symm

def Setup.densityOf (u : Setup n m r) (a : Traces.State) (t : Zone) (X Y : Row n) :=
  a.select r u.M u.T t X Y * a.mass u.G u.H X Y

theorem Admissible.read_state (h : Admissible u z) (a : Traces.State) (t : Zone) (j : ℕ)
    (s : Sample) :
    u.book.part (State.tag a) t j s = JointAvg r (fun X Y =>
      u.densityOf a t X Y * (chosen u t ((State.tag a).choose X Y)^j * s.expr u (State.tag a) X Y)) := by
  simp only [h.read_part,state_tag,tag_select,Setup.densityOf,mul_assoc]

end Erdos1020.Slice.Traces.Moments
end
end FileRuleZones

/- Erdos1020General/RuleProducts.lean -/
section FileRuleProducts
/-! Products of local features and field variables, allowing a power of the selected mark. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ}

inductive Part where
  | plain (p : List ℕ)
  | field (c : Charge)

def Part.pair : Part → Part → Sample
  | .plain p, .plain q => .raw (p++q)
  | .plain p, .field c | .field c, .plain p => .field c p
  | .field c, .field e => .square c e

def Part.atPair (u : Setup n m r) (s : Tag) (X Y : Row n) : Part → ℝ
  | .plain p => monomial u.c p (s.choose X Y)
  | .field c => c.value m r u.G u.H X

theorem Part.product (u : Setup n m r) (s : Tag) (X Y : Row n) (a b : Part) :
    (a.pair b).expr u s X Y = a.atPair u s X Y * b.atPair u s X Y := by
  cases a <;> cases b <;> simp only [pair,Sample.expr,atPair,mono_append]
  ring

structure LocalTerm where
  mark : ℕ
  part : Part
  coeff : ℝ

def LocalTerm.value (u : Setup n m r) (s : Tag) (t : Zone) (a : LocalTerm) (X Y : Row n) :=
  a.coeff * (chosen u t (s.choose X Y)^a.mark * a.part.atPair u s X Y)

def Book.localCell (v : Book n m r) (a : Traces.State) (t : Zone) (i j : LocalTerm) :=
  i.coeff * j.coeff * v.part (State.tag a) t (i.mark+j.mark) (i.part.pair j.part)

def Book.localBlock (v : Book n m r) (a : Traces.State) (t : Zone) (F : Fin d → LocalTerm) : Sheet :=
  ⟨d,fun i j => v.localCell a t (F i) (F j)⟩

theorem Admissible.localCell (h : Admissible u z) (a : Traces.State) (t : Zone) (i j : LocalTerm) :
    u.book.localCell a t i j = JointAvg r (fun X Y =>
      u.densityOf a t X Y * (i.value u (State.tag a) t X Y * j.value u (State.tag a) t X Y)) := by
  rw [Book.localCell,h.read_state,← JointAvg.scale]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [Part.product,pow_add,LocalTerm.value,LocalTerm.value]
  ring

theorem Admissible.localBlock (h : Admissible u z) (a : Traces.State) (t : Zone)
    (F : Fin d → LocalTerm) : (u.book.localBlock a t F).holds := by
  have hr := h.frame.hr
  simp only [Sheet.holds,Book.localBlock,h.localCell]
  exact a.gram h.line.toPair (by omega) u.M u.T t (fun i => (F i).value u (State.tag a) t)

structure Plain where
  mark : ℕ
  powers : List ℕ
  coeff : ℝ

def Plain.value (u : Setup n m r) (t : Zone) (a : Plain) (X : Row n) :=
  a.coeff * (chosen u t X^a.mark * monomial u.c a.powers X)

def Book.plainCell (v : Book n m r) (a : Traces.State) (t : Zone) (i j : Plain) :=
  i.coeff * j.coeff * v.part (State.tag a) t (i.mark+j.mark) (.raw (i.powers++j.powers))

def Book.fieldCell (v : Book n m r) (a : Traces.State) (t : Zone) (i j : Plain) (c : Charge) :=
  i.coeff * j.coeff * v.part (State.tag a) t (i.mark+j.mark) (.field c (i.powers++j.powers))

def Plain.pair (u : Setup n m r) (a : Traces.State) (t : Zone) (i j : Plain) (X Y : Row n) :=
  i.value u t ((State.tag a).choose X Y) * j.value u t ((State.tag a).choose X Y)

theorem Admissible.plainCell (h : Admissible u z) (a : Traces.State) (t : Zone) (i j : Plain) :
    u.book.plainCell a t i j =
      JointAvg r (fun X Y => u.densityOf a t X Y * i.pair u a t j X Y) := by
  rw [Book.plainCell,h.read_state,← JointAvg.scale]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [Sample.expr,pow_add,Plain.pair,Plain.value,Plain.value,mono_append]
  ring

theorem Admissible.fieldCell (h : Admissible u z) (a : Traces.State) (t : Zone) (i j : Plain)
    (c : Charge) :
    u.book.fieldCell a t i j c = JointAvg r (fun X Y =>
      u.densityOf a t X Y * c.value m r u.G u.H X * i.pair u a t j X Y) := by
  rw [Book.fieldCell,h.read_state,← JointAvg.scale]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [Sample.expr,pow_add,Plain.pair,Plain.value,Plain.value,mono_append]
  ring

end Erdos1020.Slice.Traces.Moments
end
end FileRuleProducts

/- Erdos1020General/RulePayments.lean -/
section FileRulePayments
/-! Positive matrices weighted by the two upper residuals and the lower conditional residual. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ}

def Book.paidBlock (v : Book n m r) (a : Traces.State) (t : Zone) (F : Fin d → Plain) : Sheet :=
  ⟨d,fun i j => v.fieldCell a t (F i) (F j) .U⟩

def Book.smallCell (v : Book n m r) (a : Traces.State) (t : Zone) (i j : Plain) :=
  (1-lowerFail m r-v.h)*v.plainCell a t i j + rate n r*v.fieldCell a t i j .J

def Book.smallBlock (v : Book n m r) (a : Traces.State) (t : Zone) (F : Fin d → Plain) : Sheet :=
  ⟨d,fun i j => v.smallCell a t (F i) (F j)⟩

def Book.bottomCell (v : Book n m r) (t : Zone) (i j : Plain) :=
  v.fieldCell .h t i j .U - 1/lowWeight (m+1) r *
    ((1-xParam m*(1/(r:ℝ)))*(upWeight m r-v.h)*v.plainCell .h t i j +
      xParam m*v.fieldCell .h t i j .J)

def Book.bottomBlock (v : Book n m r) (t : Zone) (F : Fin d → Plain) : Sheet :=
  ⟨d,fun i j => v.bottomCell t (F i) (F j)⟩

def Book.capTest (v : Book n m r) (a : Traces.State) :=
  upWeight m r * v.field (State.tag a) .U [] -
    rate n r * lowWeight (m+1) r * v.square (State.tag a) .U .U

theorem Admissible.smallCell (h : Admissible u z) (a : Traces.State) (t : Zone) (i j : Plain) :
    u.book.smallCell a t i j = JointAvg r (fun X Y =>
      u.densityOf a t X Y * topPrice m r u.H X * i.pair u a t j X Y) := by
  rw [Book.smallCell,h.read_h,h.plainCell,h.fieldCell,← JointAvg.scale,← JointAvg.scale,
    ← JointAvg.add]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [topPrice,Charge.value]
  ring

theorem Admissible.bottomCell (h : Admissible u z) (t : Zone) (i j : Plain) :
    u.book.bottomCell t i j = JointAvg r (fun X Y =>
      zoneWeight (r-1) u.M u.T t Y * u.H Y * lowerPrice m r u.G u.H X *
        (i.value u t Y * j.value u t Y)) := by
  rw [Book.bottomCell,h.read_h,h.plainCell,h.fieldCell,h.fieldCell,← JointAvg.scale,
    ← JointAvg.scale,← JointAvg.add,← JointAvg.scale,← JointAvg.sub]
  refine JointAvg.congr fun X _ Y _ => ?_
  simp only [Charge.value,Setup.densityOf,State.select,State.mass,Plain.pair,
    State.tag,Tag.choose,Tag.lower,↓reduceIte,lowerPrice]
  ring

theorem Admissible.upperBlocks (h : Admissible u z) (a : Traces.State) (ha : a.good)
    (t : Zone) (F : Fin d → Plain) :
    (u.book.paidBlock a t F).holds ∧ (u.book.smallBlock a t F).holds := by
  obtain ⟨p,q,-⟩ := h.frame.upper_grams h.line.toPair h.previous.rows a ha t
    (fun i X Y => (F i).value u t ((State.tag a).choose X Y))
  simp only [Sheet.holds,Book.paidBlock,Book.smallBlock,h.fieldCell,h.smallCell]
  exact ⟨p,q⟩

theorem Admissible.bottomBlock (h : Admissible u z) (t : Zone) (F : Fin d → Plain) :
    (u.book.bottomBlock t F).holds := by
  simp only [Sheet.holds,Book.bottomBlock,h.bottomCell]
  exact h.frame.lower_gram h.line.toPair h.previous.rows t (fun i => (F i).value u t)

theorem Admissible.capTest (h : Admissible u z) (a : Traces.State) (ha : a.good) :
    0 ≤ u.book.capTest a := by
  have p := (h.frame.upper_grams h.line.toPair h.previous.rows a ha .whole
    (fun (_ : Fin 1) _ _ => 1)).2.2 (fun _ => 1)
  have e : u.book.capTest a = JointAvg r (fun X Y => a.select r u.M u.T .whole X Y *
      a.mass u.G u.H X Y * Traces.topCap m r u.G u.H X) := by
    rw [Book.capTest,read_field,read_square,← JointAvg.scale,← JointAvg.scale,← JointAvg.sub]
    refine JointAvg.congr fun X _ Y _ => ?_
    have s : a.select r u.M u.T .whole X Y = 1 := by cases a <;> rfl
    simp only [state_tag,monomial,List.map_nil,List.prod_nil,s,Charge.value,Traces.topCap]
    ring
  rw [e]
  simpa [form,localGram] using p

end Erdos1020.Slice.Traces.Moments
end
end FileRulePayments
