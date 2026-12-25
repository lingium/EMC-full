module

public import Vendor.Erdos1020General.Group24RuleCosts
public import Vendor.Erdos1020General.Group08WeightProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/ReduceSmall.lean -/
section FileReduceSmall
/-! Eliminate low-order population and marginal variables from both layers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

theorem Admissible.g_nil (h : Admissible u z) : u.book.raw .g [] = u.book.g := by
  rw [row_mean,(row_one u).2.1,h.read_g]

theorem Admissible.h_nil (h : Admissible u z) : u.book.raw .h [] = u.book.h := by
  rw [h_raw u [] h.frame.within.le,h.read_h]
  simp [monomial]

theorem Admissible.d_zero (h : Admissible u z) :
    u.book.bin .d 0 0 (.raw []) = 1-u.book.z0 := by
  have t := h.level_range false
  have e := h.no_mark false true []
  have a : (layer (level r false) u.T).Nonempty := powersetCard_nonempty.mpr t.2
  simp only [Setup.siteFn,↓reduceIte,show monomial u.c [] = fun _ => 1 by rfl,
    mul_one,avg_sub,avg_const a] at e
  exact e

theorem Admissible.d_one (h : Admissible u z) :
    u.book.bin .d 1 0 (.raw []) = u.book.t0 := by
  have e := h.read_missed false 0
  simp only [pow_zero,one_mul] at e
  change _ = single r u.M (ind u.G) u.T
  rw [single,one_block]
  exact e

theorem Admissible.h_zero (h : Admissible u z) :
    u.book.bin .h 0 0 (.raw []) = u.book.z1 := by
  have e := h.no_mark true false []
  simp only [show monomial u.c [] = fun _ => 1 by rfl,mul_one] at e
  exact e

theorem Admissible.h_one (h : Admissible u z) :
    u.book.bin .h 1 0 (.raw []) = 1-u.book.t1 := by
  have e := h.one_mark true false 0 []
  have t := (h.level_range true).2
  have a : (layer (level r true - 1) u.T).Nonempty := powersetCard_nonempty.mpr (by omega)
  change _ = 1-single (level r true) u.M u.H u.T
  simp only [show monomial u.c [] = fun _ => 1 by rfl,mul_one,pow_zero] at e
  rw [single,one_block]
  simp only [withMark,avg_sub,avg_const a,avg_const h.frame.nonempty.1,sub_sub_cancel]
  exact e

def Book.cheap (v : Book n m r) : Key → ℝ
  | .power 0 => kap n r*n
  | .power 1 => 0
  | .power 2 => v.energy
  | .top 0 => markScale n m r
  | .moment .g (.raw []) => v.g
  | .moment .h (.raw []) => v.h
  | .moment .h (.field b []) => v.field .w b []
  | .bin .d 0 0 (.raw []) => 1-v.z0
  | .bin .d 1 0 (.raw []) => v.t0
  | .bin .h 0 0 (.raw []) => v.z1
  | .bin .h 1 0 (.raw []) => 1-v.t1
  | k => v.get k

def Book.simplified (v : Book n m r) := v.withKeys v.cheap

theorem Admissible.cheap (h : Admissible u z) (k : Key) :
    u.book.cheap k = u.book.get k := by
  unfold Book.cheap
  split
  · change _ = u.book.S 0
    rw [read_S,mass_zero,card_univ,Fintype.card_fin]
  · change _ = u.book.S 1
    rw [read_S,powMass]
    simp only [pow_one,zero_sum,mul_zero]
  · rfl
  · change _ = u.book.mark 0
    rw [read_mark,mass_zero,h.frame.size,markScale]
  · exact h.g_nil.symm
  · exact h.h_nil.symm
  · rfl
  · exact h.d_zero.symm
  · exact h.d_one.symm
  · exact h.h_zero.symm
  · exact h.h_one.symm
  rfl

theorem Admissible.simplified (h : Admissible u z) : u.book.simplified = u.book :=
  Book.withKeys_eq _ h.cheap

end Erdos1020.Slice.Traces.Moments
end
end FileReduceSmall

/- Erdos1020General/ReduceStates.lean -/
section FileReduceStates
/-! Rewrite the flag states in the bases used by the plain and conditional columns. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def oneState (s : Sample) : Tag → ℝ
  | .t => upWeight m r*v.get (.moment .g s) + lowWeight m r*v.get (.moment .w s)
  | .v => v.get (.moment .g s) - v.get (.moment .w s)
  | .d => v.get (.moment .p s) - v.get (.moment .g s)
  | .q => v.get (.moment .o s) - v.get (.moment .h s)
  | a => v.get (.moment a s)

def squareState (b c : Charge) : Tag → ℝ
  | .p | .o => v.square .w b c + v.square .v b c + v.square .d b c
  | .g => v.square .w b c + v.square .v b c
  | .h => v.square .w b c
  | .q => v.square .v b c + v.square .d b c
  | .t => v.square .w b c + upWeight m r*v.square .v b c
  | a => v.square a b c

def binState (d j : ℕ) (s : Sample) : Tag → ℝ
  | .g => v.bin .p d j s - v.bin .d d j s
  | .v => v.bin .p d j s - v.bin .d d j s - v.bin .w d j s
  | .q => v.bin .o d j s - v.bin .h d j s
  | .t => upWeight m r*(v.bin .p d j s - v.bin .d d j s) + lowWeight m r*v.bin .w d j s
  | a => v.bin a d j s

def statesKey : Key → ℝ
  | .moment a (.square b c) => v.squareState b c a
  | .moment a s => v.oneState s a
  | .bin a d j s => v.binState d j s a
  | k => v.get k

def rebased := v.withKeys v.statesKey

end Book

theorem oneState_eq (u : Setup n m r) (s : Sample) (a : Tag) :
    u.book.oneState s a = u.book.get (.moment a s) := by
  cases a <;> try rfl
  all_goals
    simp only [Book.oneState,read_sample,← JointAvg.scale,← JointAvg.add,← JointAvg.sub]
    refine JointAvg.congr fun X _ Y _ => ?_
    cases s <;> simp only [Sample.expr,Tag.value,Tag.choose,Tag.lower,Score,
      Bool.false_eq_true,↓reduceIte] <;> ring

theorem squareState_eq (u : Setup n m r) (b c : Charge) (a : Tag) :
    u.book.squareState b c a = u.book.square a b c := by
  cases a <;> try rfl
  all_goals
    simp only [Book.squareState,read_square,← JointAvg.scale,← JointAvg.add]
    refine JointAvg.congr fun X _ Y _ => ?_
    simp only [Tag.value,Score,upWeight]
    ring

theorem binState_eq (u : Setup n m r) (d j : ℕ) (s : Sample) (a : Tag) :
    u.book.binState d j s a = u.book.bin a d j s := by
  cases a <;> try rfl
  all_goals
    simp only [Book.binState,read_bin,← JointAvg.scale,← JointAvg.add,← JointAvg.sub]
    refine JointAvg.congr fun X _ Y _ => ?_
    cases s <;> simp only [Sample.expr,Tag.value,Tag.choose,Tag.rank,Tag.lower,Score,
      Bool.false_eq_true,↓reduceIte] <;> ring

theorem rebased_eq (u : Setup n m r) : u.book.rebased = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  cases k <;> try rfl
  · rename_i a t
    cases t
    · exact oneState_eq _ _ _
    · exact oneState_eq _ _ _
    exact squareState_eq _ _ _ _
  exact binState_eq _ _ _ _ _

end Erdos1020.Slice.Traces.Moments
end
end FileReduceStates

/- Erdos1020General/ReduceRaw.lean -/
section FileReduceRaw
/-! Unconditional raw moments from uniform sampling, one insertion or the linear projection. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def plainRaw (s : ℕ) (p : List ℕ) := draw s n v.allPower p
def gainRaw (j : ℕ) :=
  (v.mu * inflation n r * v.S j + lowWeight (m+1) r * v.S (j+1) -
    lowWeight m r * v.raw .w [j])/upWeight m r

def restoreKey : Key → ℝ
  | .moment .p (.raw p) => v.plainRaw r p
  | .moment .o (.raw p) => v.plainRaw (r-1) p
  | .moment .w (.raw p) => v.crossRow [] p
  | k => v.get k

def restore := v.withKeys v.restoreKey

def gainKey : Key → ℝ
  | .moment .g (.raw [j]) => v.gainRaw j
  | .moment .g (.field .J []) =>
      (lowWeight (m+1) r*(v.field .w .U []-v.offset*v.h) -
        lowWeight m r*v.field .w .J []) / upWeight m r
  | k => v.get k

def project := v.withKeys v.gainKey

end Book

theorem Admissible.plainRaw (h : Admissible u z) {s : ℕ} (hs : s ≤ n) (p : List ℕ) :
    u.book.plainRaw s p = mean s (monomial u.c p) := by
  rw [Book.plainRaw,funext h.read_all,mean,space,
    sample (by simpa using hs : s ≤ (univ : Row n).card),card_univ,Fintype.card_fin]

theorem Admissible.restoreKey (h : Admissible u z) (k : Key) :
    u.book.restoreKey k = u.book.get k := by
  unfold Book.restoreKey
  split
  · rename_i p
    change _ = u.book.raw .p p
    rw [row_mean,h.plainRaw h.frame.within.le]
    rfl
  · rename_i p
    change _ = u.book.raw .o p
    rw [read_raw,h.plainRaw (le_trans (Nat.sub_le _ _) h.frame.within.le),
      ← JointAvg.lower h.frame.within.le]
    simp only [Tag.value,one_mul]
    rfl
  · rename_i p
    change _ = u.book.raw .w p
    rw [h.crossRow,read_raw]
    simp only [show monomial u.c [] = fun _ => 1 by rfl,mul_one]
    rfl
  rfl

theorem Admissible.gainRaw (h : Admissible u z) (j : ℕ) :
    u.book.gainRaw j = u.book.raw .g [j] := by
  rw [Book.gainRaw,h.read_mu,read_S,read_S,row_mean,row_mean]
  rw [show u.row .w [j] = fun X => nested (r-1) u.H X * power u.c j X by
    ext X; rw [Setup.row,mono_single],
    show u.row .g [j] = fun X => ind u.G X * power u.c j X by
    ext X; rw [Setup.row,mono_single]]
  exact (h.frame.raw_gain u.G u.H j).symm

theorem Admissible.project (h : Admissible u z) : u.book.project = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  unfold Book.gainKey
  split
  · exact h.gainRaw _
  · change _ = u.book.field .g .J []
    simp only [row_field,h.read_offset,h.read_h,(row_one u).2.2.1,(row_one u).2.1]
    exact (h.frame.field_gain u.G u.H).symm
  rfl

theorem Admissible.restore (h : Admissible u z) : u.book.restore = u.book :=
  Book.withKeys_eq _ h.restoreKey

end Erdos1020.Slice.Traces.Moments
end
end FileReduceRaw

/- Erdos1020General/ReduceAway.lean -/
section FileReduceAway
/-! Integrate the distinct-label recursion after removing the observed upper row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def awayInject (P : ℕ → ℝ) (f : List ℕ → ℝ) : ℕ → List ℕ → List ℕ → ℝ
  | 0, _, q => f q
  | _+1, [], q => f q
  | k+1, i :: p, q =>
    P i * awayInject P f k p q - awayInject P f k p (i :: q) -
      Sampling.total (merge i p) (fun d => awayInject P f k d q)

def awayDraw (s N : ℕ) (P : ℕ → ℝ) (f : List ℕ → ℝ) (p : List ℕ) : ℝ :=
  Sampling.total (occupy p) fun d => inclusionProb N s d.length * awayInject P f d.length d []

def complementPower (P : ℕ → ℝ) (c : Fin n → ℝ) (X : Row n) (i : ℕ) :=
  P i - power c i X

variable {F : Row n → ℝ} {f : List ℕ → ℝ} {c : Fin n → ℝ}

theorem awayInject_eq (S : Finset (Row n)) (P : ℕ → ℝ)
    (hf : ∀ q, f q = avg S (fun X => F X * monomial c q X))
    (k : ℕ) (p q : List ℕ) :
    awayInject P f k p q = avg S (fun X =>
      F X * monomial c q X * inject (complementPower P c X) k p) := by
  induction k generalizing p q with
  | zero => simp only [awayInject,inject,mul_one,hf]
  | succ k ih =>
    cases p with
    | nil => simp only [awayInject,inject,mul_one,hf]
    | cons i p =>
      rw [awayInject]
      simp only [ih]
      rw [← avg_mul_left,← avg_sub,← avg_total S (merge i p)
        (fun X d => F X*monomial c q X*inject (complementPower P c X) k d),← avg_sub]
      refine avg_congr fun X _ => ?_
      rw [inject,mul_sub,total_scale,mono_cons,complementPower]
      ring

theorem awayDraw_eq (S : Finset (Row n)) (P : ℕ → ℝ)
    (hf : ∀ q, f q = avg S (fun X => F X * monomial c q X))
    (s N : ℕ) (p : List ℕ) :
    awayDraw s N P f p = avg S (fun X => F X * draw s N (complementPower P c X) p) := by
  simp only [awayDraw,draw,total_scale]
  rw [avg_total S (occupy p) (fun X d =>
    F X*(inclusionProb N s d.length*inject (complementPower P c X) d.length d))]
  refine total_congr _ fun d _ => ?_
  rw [awayInject_eq S P hf,← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [show monomial c [] X = 1 by rfl]
  ring

def Book.away (v : Book n m r) (a : Tag) (p : List ℕ) :=
  awayDraw r (n-r) v.allPower (v.raw a) p

theorem Admissible.away (h : Admissible u z) (a : Tag) (f : Row n → ℝ)
    (ha : ∀ q, u.book.raw a q = ip r f (monomial u.c q)) (p : List ℕ) :
    u.book.away a p = ip r f (offMoment r u.c p) := by
  rw [Book.away,funext h.read_all,awayDraw_eq (space r (Fin n)) _
    (F := f) (c := u.c) ha]
  rfl

end Erdos1020.Slice.Traces.Moments
end
end FileReduceAway

/- Erdos1020General/ReduceField.lean -/
section FileReduceField
/-! Recover the plain upper field moments from raw flag moments. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def awayCov (a : Tag) (w : ℝ) (p : List ℕ) :=
  (v.away a p - v.away .p p * w)/rate n r

def plainField (p : List ℕ) : Charge → ℝ
  | .U => v.offset * v.raw .p p - v.awayCov .t v.mu p / lowWeight (m+1) r
  | .J => -v.awayCov .w v.h p

def upperKey : Key → ℝ
  | .moment .p (.field b p) => v.plainField p b
  | k => v.get k

def upperFields := v.withKeys v.upperKey

end Book

theorem raw_one_ip (u : Setup n m r) (p : List ℕ) :
    u.book.raw .p p = ip r (fun _ => 1) (monomial u.c p) := by
  rw [row_mean]
  simp only [ip,dot,one_mul]
  rfl

theorem Admissible.away_plain (h : Admissible u z) (p : List ℕ) :
    u.book.away .p p = mean r (offMoment r u.c p) := by
  rw [h.away .p _ (raw_one_ip u)]
  simp only [ip,dot,one_mul]
  rfl

theorem Admissible.awayCov (h : Admissible u z) (a : Tag) (f : Row n → ℝ)
    (ha : ∀ q, u.book.raw a q = ip r f (monomial u.c q)) (p : List ℕ) :
    u.book.awayCov a (mean r f) p = cov r f (shiftedOff r u.c p) := by
  unfold shiftedOff
  rw [Book.awayCov,h.away _ f ha,h.away_plain,centre h.frame.within.le,ip,ip,comm _ f]

theorem raw_t_ip (u : Setup n m r) (p : List ℕ) :
    u.book.raw .t p = ip r (upperTest m r u.G u.H) (monomial u.c p) := row_mean _ _ _

theorem raw_w_ip (u : Setup n m r) (p : List ℕ) :
    u.book.raw .w p = ip r (nested (r-1) u.H) (monomial u.c p) := row_mean _ _ _

theorem Admissible.plainField (h : Admissible u z) (p : List ℕ) (b : Charge) :
    u.book.plainField p b = u.book.field .p b p := by
  rw [row_field]
  cases b
  · rw [Book.plainField,h.read_mu,h.read_offset,h.awayCov .t _ (raw_t_ip u),row_mean]
    exact (field_U h.frame _ _ _ _).symm
  rw [Book.plainField,h.read_h,← lower_identity h.frame.within.le,
    h.awayCov .w _ (raw_w_ip u)]
  exact (field_J h.frame _ _ _).symm

theorem Admissible.upperFields (h : Admissible u z) : u.book.upperFields = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  unfold Book.upperKey
  split
  · exact h.plainField _ _
  rfl

end Erdos1020.Slice.Traces.Moments
end
end FileReduceField

/- Erdos1020General/ReduceDelete.lean -/
section FileReduceDelete
/-! The plain lower field moment by deleting one uniformly chosen point. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

theorem mono_shift (p : List ℕ) {c : Fin n → ℝ} {X Y : Row n} {a d : ℝ}
    (e : ∀ i, power c i Y = power c i X+a*d^i) :
    monomial c p Y = Sampling.total (divide p)
      (fun z => a^z.2.length * d^z.2.sum * monomial c z.1 X) := by
  induction p with
  | nil => simp [monomial,divide]
  | cons i p ih =>
    rw [mono_cons,e,ih,add_mul,total_scale,total_scale,divide,total_append,total_map,total_map]
    congr 1
    · refine total_congr _ fun q _ => ?_
      rw [mono_cons]
      ring
    refine total_congr _ fun q _ => ?_
    rw [List.sum_cons,List.length_cons,pow_add,pow_succ]
    ring

theorem mono_add (c : Fin n → ℝ) (p : List ℕ) {i : Fin n} {X : Row n} (hi : i ∉ X) :
    monomial c p (insert i X) =
      Sampling.total (divide p) (fun z => c i^z.2.sum * monomial c z.1 X) := by
  have e : ∀ j, power c j (insert i X) = power c j X+1*c i^j := by
    intro j
    rw [power_insert hi,one_mul,add_comm]
  simpa only [one_pow,one_mul] using mono_shift p e

theorem mono_sub (hr : 1 ≤ r) (c : Fin n → ℝ) (p : List ℕ) {X : Row n}
    (hx : X.card = r) :
    nested (r-1) (monomial c p) X =
      Sampling.total (divide p) (fun z => ((-1:ℝ)^z.2.length / r) *
        monomial c (z.2.sum :: z.1) X) := by
  have e (i : Fin n) (hi : i ∈ X) :
      monomial c p (X.erase i) = Sampling.total (divide p)
        (fun z => (-1:ℝ)^z.2.length * c i^z.2.sum * monomial c z.1 X) := by
    refine mono_shift p fun j => ?_
    rw [power,power,sum_erase_eq_sub hi]
    ring
  rw [nested,delete_avg hr hx,sum_congr rfl e,sum_total X (divide p)
    (fun i z => (-1:ℝ)^z.2.length * c i^z.2.sum * monomial c z.1 X),
    div_eq_inv_mul,total_scale]
  refine total_congr _ fun t _ => ?_
  rw [← sum_mul,← mul_sum,mono_cons,power]
  ring

def Book.plainLower (v : Book n m r) (b : Charge) (p : List ℕ) :=
  Sampling.total (divide p) (fun a =>
    ((-1:ℝ)^a.2.length/r) * v.field .p b (a.2.sum :: a.1))

def Book.lowerKey (v : Book n m r) : Key → ℝ
  | .moment .o (.field b p) => v.plainLower b p
  | k => v.get k

def Book.lowerFields (v : Book n m r) := v.withKeys v.lowerKey

theorem Admissible.plainLower (h : Admissible u z) (b : Charge) (p : List ℕ) :
    u.book.plainLower b p = u.book.field .o b p := by
  let f := b.value m r u.G u.H
  have hr := h.frame.hr
  have a : ∀ X ∈ space r (Fin n), f X*nested (r-1) (monomial u.c p) X =
      Sampling.total (divide p) (fun t =>
        ((-1:ℝ)^t.2.length/r) * (f X*monomial u.c (t.2.sum :: t.1) X)) := by
    intro X hx
    rw [mono_sub (by omega : 1 ≤ r) u.c p (mem_powersetCard.mp hx).2,total_scale]
    exact total_congr _ fun _ _ => mul_left_comm _ _ _
  rw [row_field]
  change _ = avg (space r (Fin n)) (fun X => f X*nested (r-1) (monomial u.c p) X)
  rw [avg_congr a,avg_total (space r (Fin n)) (divide p)
    (fun X t => ((-1:ℝ)^t.2.length/r)*(f X*monomial u.c (t.2.sum :: t.1) X)),Book.plainLower]
  refine total_congr _ fun t _ => ?_
  rw [row_field,avg_mul_left]
  rfl

theorem Admissible.lowerFields (h : Admissible u z) : u.book.lowerFields = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  unfold Book.lowerKey
  split
  · exact h.plainLower _ _
  rfl

end Erdos1020.Slice.Traces.Moments
end
end FileReduceDelete

/- Erdos1020General/ReduceJoint.lean -/
section FileReduceJoint
/-! Recover redundant joint entries from the affine directions and the two fields. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def jointCov (i j : Fin 12) :=
  v.jointProduct i j - v.raw (coded i) (code i).2 * v.raw (coded j) (code j).2

def reducedFirst (i j : Fin 12) :=
  if j.val < 3 then v.jointCov i j
  else if j = 3 then lowWeight (m+1) r * v.jointCov i 0
  else if i = 4 ∧ j = 4 then v.get .h1
  else v.get (.first i j)

def reducedMove (i j : Fin 12) :=
  if j.val < 3 then v.jointCov i j
  else if j = 3 then
    lowWeight (m+1) r * (v.field (coded i) .U (code i).2 - v.offset * v.raw (coded i) (code i).2)
  else if j = 4 then v.field (coded i) .J (code i).2
  else v.get (.move i j)

def jointKey : Key → ℝ
  | .first i j => v.reducedFirst i j
  | .move i j => v.reducedMove i j
  | k => v.get k

def projected := v.withKeys v.jointKey

end Book

theorem affine_direction (u : Setup n m r) (j : Fin 12) (l : j.val < 3) :
    ∃ c : Fin n → ℝ, jointFlags m r u.G u.H j = plain (lin c) ∧
      jointRows m r u.G u.H j = lin c := by
  have e : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases e with rfl|rfl|rfl
  · exact ⟨u.c,rfl,rfl⟩
  · exact ⟨fun i => u.c i^2,rfl,rfl⟩
  exact ⟨fun i => u.c i^3,rfl,rfl⟩

theorem Admissible.jointCov (h : Admissible u z) (i j : Fin 12) (l : j.val < 3) :
    u.book.jointCov i j = cov r (jointRows m r u.G u.H i) (jointRows m r u.G u.H j) := by
  obtain ⟨c,a,b⟩ := affine_direction u j l
  have e : Same r (Traces.project r u.H (jointFlags m r u.G u.H i)) (jointRows m r u.G u.H i) :=
    Direction.agree _ _ _ _ _
  rw [Book.jointCov,h.jointProduct,code_mean,code_mean,cov,a,b,product_comm,product_plain]
  congr 1
  rw [ip,comm,← ip]
  exact e.ip (fun _ _ => rfl)

theorem Admissible.reducedFirst (h : Admissible u z) (i j : Fin 12) :
    u.book.reducedFirst i j = u.book.get (.first i j) := by
  change _ = linearGram r (jointRows m r u.G u.H i) (jointRows m r u.G u.H j)
  have hr := h.frame.hr
  rw [Book.reducedFirst]
  split
  · rename_i l
    obtain ⟨c,_,b⟩ := affine_direction u j l
    rw [h.jointCov i j l,b,gram_lin (by omega) h.frame.within]
  split
  · subst j
    rw [gram_flip,h.jointCov i 0 (by decide)]
    exact (h.frame.row_first u.G u.H i).symm
  split
  · rename_i e
    rw [e.1,e.2,row_hit,read_h1]
  rfl

theorem Admissible.reducedMove (h : Admissible u z) (i j : Fin 12) :
    u.book.reducedMove i j = u.book.get (.move i j) := by
  change _ = ip r (D r (jointRows m r u.G u.H i)) (jointRows m r u.G u.H j)
  have hr := h.frame.hr
  have t := h.frame.row_move u.G u.H i
  rw [Book.reducedMove]
  split
  · rename_i l
    obtain ⟨c,_,b⟩ := affine_direction u j l
    rw [h.jointCov i j l,b,disjoint_lin (by omega) h.frame.room_all]
  split
  · subst j
    rw [code_field,code_mean,h.read_offset,D_symmetric (by omega) h.frame.within]
    exact t.1.symm
  split
  · subst j
    rw [code_field,D_symmetric (by omega) h.frame.within]
    exact t.2.symm
  rfl

theorem Admissible.projected (h : Admissible u z) : u.book.projected = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  cases k <;> try rfl
  · exact h.reducedFirst _ _
  exact h.reducedMove _ _

end Erdos1020.Slice.Traces.Moments
end
end FileReduceJoint

/- Erdos1020General/ReducePlain.lean -/
section FileReducePlain
/-! Sampling the unweighted rows at the first two mark counts. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def plainSelected (s : ℕ) (p : List ℕ) := draw s ((m+1)*(r-1)) v.volume p
def markedAverage (j : ℕ) := v.mark j / markScale n m r
def plainSingle (s j : ℕ) (p : List ℕ) :=
  Sampling.total (divide p) fun a => v.markedAverage (j+a.2.sum)*v.plainSelected (s-1) a.1

def plainKey : Key → ℝ
  | .bin .p 0 0 (.raw p) => v.plainSelected r p
  | .bin .o 0 0 (.raw p) => v.plainSelected (r-1) p
  | .bin .p 1 j (.raw p) => v.plainSingle r j p
  | .bin .o 1 j (.raw p) => v.plainSingle (r-1) j p
  | k => v.get k

def resampled := v.withKeys v.plainKey

end Book

theorem Admissible.plainSelected (h : Admissible u z) {s : ℕ} (hs : s ≤ u.T.card)
    (p : List ℕ) :
    u.book.plainSelected s p = avg (layer s u.T) (monomial u.c p) := by
  have e : u.book.volume = fun j => power u.c j u.T := funext h.volume
  rw [Book.plainSelected,e,← h.frame.pop,sample hs]

theorem Admissible.markedAverage (h : Admissible u z) (j : ℕ) :
    u.book.markedAverage j = avg u.M (fun i => u.c i^j) := by
  rw [Book.markedAverage,read_mark,powMass,K5M2.sum_eq_card_mul_avg u.M,h.frame.size,
    ← mul_assoc]
  exact mul_div_cancel_left₀ _ h.scale_pos.ne'

theorem Admissible.mark_add (h : Admissible u z) (s j : ℕ) (p : List ℕ) (f : Row n → ℝ) :
    avg u.M (fun i => avg (layer s u.T) fun X =>
      f X * (u.c i^j * monomial u.c p (insert i X))) =
    Sampling.total (divide p) (fun a =>
      u.book.markedAverage (j+a.2.sum)*avg (layer s u.T) (fun X => f X*monomial u.c a.1 X)) := by
  simp only [h.markedAverage,← avg_mul_right,← avg_total,← avg_mul_left]
  rw [avg_swap]
  refine avg_congr fun X hx => avg_congr fun i hi => ?_
  have hd := h.frame.order.disjoint.mono_right (mem_powersetCard.mp hx).1
  rw [mono_add u.c p (disjoint_left.mp hd hi),total_scale,total_scale]
  refine total_congr _ fun a _ => ?_
  rw [pow_add]
  ring

def plainTag (l : Bool) : Tag := if l then .o else .p

theorem Admissible.plainBin (h : Admissible u z) (l : Bool) {d : ℕ}
    (hd : d ≤ 1) (j : ℕ) (p : List ℕ) :
    u.book.bin (plainTag l) d j (.raw p) =
      block (level r l) d u.M (fun X =>
        markValue u.M u.c X^j * monomial u.c p X) u.T := by
  have a := (h.level_range l).1
  have b := h.frame.hm
  have e := zone_fixed h.frame.order.disjoint h.frame.all
    (by rw [h.frame.size]; omega : d ≤ min (level r l) u.M.card) (h.level_range l).2
    (fun X => markValue u.M u.c X^j * monomial u.c p X)
  rw [← e,read_bin]
  cases l <;> simp only [level,plainTag,Tag.value,one_mul,↓reduceIte,Bool.false_eq_true]
  · rw [← JointAvg.upper]
    rfl
  rw [← JointAvg.lower h.frame.within.le]
  rfl

theorem Admissible.plainNone (h : Admissible u z) (l : Bool) (p : List ℕ) :
    u.book.plainSelected (level r l) p = u.book.bin (plainTag l) 0 0 (.raw p) := by
  simp only [h.plainBin l (Nat.zero_le 1),block_zero,pow_zero,one_mul,
    h.plainSelected (h.level_range l).2]

theorem mark_identity (hd : Disjoint M T) {i : Fin n} {X : Row n}
    (hi : i ∈ M) (hx : X ⊆ T) (c : Fin n → ℝ) : markValue M c (insert i X) = c i := by
  have e : M ∩ insert i X = {i} := by
    have d := hd.mono_right hx
    ext a
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun ⟨ha,t⟩ => t.resolve_right (disjoint_left.mp d ha),
      by rintro rfl; exact ⟨hi,Or.inl rfl⟩⟩
  simp only [markValue,e,lin,sum_singleton]

theorem Admissible.plainSingle (h : Admissible u z) (l : Bool) (j : ℕ) (p : List ℕ) :
    u.book.plainSingle (level r l) j p = u.book.bin (plainTag l) 1 j (.raw p) := by
  have t := (h.level_range l).2
  have v := h.mark_add (level r l - 1) j p (fun _ => 1)
  simp only [one_mul] at v
  simp only [Book.plainSingle,h.plainSelected (by omega : level r l - 1 ≤ u.T.card),
    h.plainBin l le_rfl,one_block,← v]
  refine avg_congr fun i hi => avg_congr fun X hx => ?_
  dsimp only
  rw [mark_identity h.frame.order.disjoint hi (mem_powersetCard.mp hx).1]

theorem Admissible.resampled (h : Admissible u z) : u.book.resampled = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  unfold Book.plainKey
  split
  · exact h.plainNone false _
  · exact h.plainNone true _
  · exact h.plainSingle false _ _
  · exact h.plainSingle true _ _
  rfl

end Erdos1020.Slice.Traces.Moments
end
end FileReducePlain

/- Erdos1020General/ReduceUnused.lean -/
section FileReduceUnused
/-! Recover the exterior point from the labels still available after deletion. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

theorem insert_from {S X : Row n} (hd : Disjoint S X) (c : Fin n → ℝ) (p : List ℕ) :
    avg S (fun i => monomial c p (insert i X)) =
      Sampling.total (divide p) (fun a =>
        power c a.2.sum S / S.card * monomial c a.1 X) := by
  rw [avg_congr (fun i hi => mono_add c p (disjoint_left.mp hd hi)),avg_total S (divide p)
    (fun i a => c i^a.2.sum * monomial c a.1 X)]
  refine total_congr _ fun a _ => ?_
  rw [avg_mul_right]
  rfl

theorem unused_free {Y : Row n} {s : ℕ} (hy : Y ∈ layer s T)
    (c : Fin n → ℝ) (p : List ℕ) :
    avg (T \ Y) (fun i => monomial c p (insert i Y)) =
      Sampling.total (divide p) (fun a =>
        (power c a.2.sum T - power c a.2.sum Y) / ((T.card:ℝ)-s) * monomial c a.1 Y) := by
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hy
  have hd : Disjoint (T \ Y) Y := disjoint_left.mpr fun _ hj => (mem_sdiff.mp hj).2
  simp only [insert_from hd,power_diff le,card_sdiff_of_subset le,
    Nat.cast_sub (show s ≤ T.card by rw [← sz]; exact card_le_card le),sz]

theorem unused_one {Y : Row n} {s : ℕ} {i : Fin n} (off : i ∉ T) (hy : Y ∈ layer s T)
    (c : Fin n → ℝ) (p : List ℕ) :
    avg (T \ Y) (fun j => monomial c p (insert j (insert i Y))) =
      Sampling.total (divide p) (fun a =>
        (power c a.2.sum T - power c a.2.sum (insert i Y) + c i^a.2.sum) /
          ((T.card:ℝ)-s) * monomial c a.1 (insert i Y)) := by
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hy
  have hd : Disjoint (T \ Y) (insert i Y) := by
    refine disjoint_right.mpr fun j hj hj' => ?_
    rcases mem_insert.mp hj with rfl | hy
    · exact off (mem_sdiff.mp hj').1
    exact (mem_sdiff.mp hj').2 hy
  rw [insert_from hd,card_sdiff_of_subset le,Nat.cast_sub (card_le_card le),sz]
  refine total_congr _ fun a _ => ?_
  rw [power_diff le,power_insert (fun h => off (le h))]
  ring

theorem Admissible.liftBin (h : Admissible u z) {d : ℕ} (hd : d ≤ 1) (j : ℕ) (p : List ℕ) :
    u.book.bin .w d j (.raw p) =
      block r d u.M (fun X =>
        nested (r-1) u.H X * (markValue u.M u.c X^j * monomial u.c p X)) u.T := by
  rw [read_bin]
  change JointAvg r (fun X Y => zoneWeight r u.M u.T (.fixed d) X *
    (u.H Y * (markValue u.M u.c X^j * monomial u.c p X))) = _
  rw [h.frame.fixed_upper hd (fun X Y => u.H Y * (markValue u.M u.c X^j * monomial u.c p X))]
  apply congrArg (fun f => block r d u.M f u.T)
  ext X
  simp only [fromUpper,avg_mul_right,nested]

theorem Admissible.liftEmpty (h : Admissible u z) (p : List ℕ) :
    u.book.bin .w 0 0 (.raw p) =
      avg (layer (r-1) u.T) (fun Y => u.H Y *
        avg (u.T \ Y) (fun i => monomial u.c p (insert i Y))) := by
  have a := h.frame.hr
  have b := h.frame.room
  simp only [h.liftBin (Nat.zero_le 1),block_zero,pow_zero,one_mul,nested,← avg_mul_right]
  rw [inside_pair (by omega : 1 ≤ r) (by omega : r ≤ u.T.card)
    (fun X Y => u.H Y * monomial u.c p X)]
  simp only [avg_mul_left]

theorem Admissible.liftSingle (h : Admissible u z) (j : ℕ) (p : List ℕ) :
    u.book.bin .w 1 j (.raw p) =
      withMark r u.M u.T (fun i X =>
        nested (r-1) u.H X * (u.c i^j * monomial u.c p X)) := by
  rw [h.liftBin le_rfl,one_block]
  refine avg_congr fun i hi => avg_congr fun X hx => ?_
  dsimp only
  rw [mark_identity h.frame.order.disjoint hi (mem_powersetCard.mp hx).1]

end Erdos1020.Slice.Traces.Moments
end
end FileReduceUnused

/- Erdos1020General/ReduceInsert.lean -/
section FileReduceInsert
/-! Restore the deleted mark or exterior point in a conditional upper-row moment. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def return0 (p : List ℕ) :=
  Sampling.total (divide p) fun a =>
    (v.volume a.2.sum * v.bin .h 0 0 (.raw a.1) -
      v.bin .h 0 0 (.raw (a.2.sum :: a.1))) / (outSize m r - (↑(r-1:ℕ):ℝ))

def fromMark (j : ℕ) (p : List ℕ) :=
  Sampling.total (divide p) fun a =>
    v.markedAverage (j+a.2.sum) * v.bin .h 0 0 (.raw a.1)

def fromTail (j : ℕ) (p : List ℕ) :=
  Sampling.total (divide p) fun a =>
    (v.volume a.2.sum * v.bin .h 1 j (.raw a.1) -
      v.bin .h 1 j (.raw (a.2.sum :: a.1)) + v.bin .h 1 (j+a.2.sum) (.raw a.1)) /
        (outSize m r - (↑(r-1-1:ℕ):ℝ))

def return1 (j : ℕ) (p : List ℕ) :=
  (1/(r:ℝ))*v.fromMark j p + (1-1/(r:ℝ))*v.fromTail j p

def insertKey : Key → ℝ
  | .bin .w 0 0 (.raw p) => v.return0 p
  | .bin .w 1 j (.raw p) => v.return1 j p
  | k => v.get k

def binnedLift := v.withKeys v.insertKey

end Book

theorem Admissible.return0 (h : Admissible u z) (p : List ℕ) :
    u.book.return0 p = u.book.bin .w 0 0 (.raw p) := by
  rw [h.liftEmpty,Book.return0]
  have e := h.no_mark true false
  change ∀ q, u.book.bin .h 0 0 (.raw q) =
    avg (layer (r-1) u.T) (fun X => u.H X * monomial u.c q X) at e
  simp only [e,h.out_size,div_eq_inv_mul,← avg_mul_left,← avg_sub,← avg_total]
  refine avg_congr fun Y hy => ?_
  rw [avg_mul_left,unused_free hy,total_scale]
  refine total_congr _ fun a _ => ?_
  simp only [mono_cons,h.volume,power]
  ring

theorem Admissible.fromMark (h : Admissible u z) (j : ℕ) (p : List ℕ) :
    u.book.fromMark j p =
      avg u.M (fun i => avg (layer (r-1) u.T) fun X =>
        u.H X * (u.c i^j * monomial u.c p (insert i X))) := by
  rw [h.mark_add,Book.fromMark]
  refine total_congr _ fun a _ => ?_
  rw [show u.book.bin .h 0 0 (.raw a.1) = _ from h.no_mark true false a.1]
  rfl

theorem Admissible.fromTail (h : Admissible u z) (j : ℕ) (p : List ℕ) :
    u.book.fromTail j p =
      avg u.M (fun i => avg (layer (r-1-1) u.T)
        (fun Y => avg (u.T \ Y) (fun a =>
          u.H (insert i Y) * (u.c i^j * monomial u.c p (insert a (insert i Y)))))) := by
  have e := h.one_mark true false
  change ∀ j q, u.book.bin .h 1 j (.raw q) =
    withMark (r-1) u.M u.T (fun i X => u.H X * (u.c i^j * monomial u.c q X)) at e
  simp only [Book.fromTail,e,withMark,h.out_size,div_eq_inv_mul,← avg_mul_left,← avg_sub,
    ← avg_add,← avg_total]
  refine avg_congr fun i hi => avg_congr fun Y hy => ?_
  rw [avg_mul_left,avg_mul_left,unused_one (disjoint_left.mp h.frame.order.disjoint hi) hy,
    total_scale,total_scale]
  refine total_congr _ fun a _ => ?_
  simp only [mono_cons,h.volume,power,pow_add]
  ring

theorem Admissible.return1 (h : Admissible u z) (j : ℕ) (p : List ℕ) :
    u.book.return1 j p = u.book.bin .w 1 j (.raw p) := by
  have a := h.frame.hr
  have b := h.frame.room
  rw [Book.return1,h.liftSingle,h.fromMark,h.fromTail]
  unfold nested
  simp only [← avg_mul_right]
  exact (single_pair (by omega : 2 ≤ r) (by omega : r-1 ≤ u.T.card)
    h.frame.order.disjoint (fun i X Y => u.H Y * (u.c i^j * monomial u.c p X))).symm

theorem Admissible.binnedLift (h : Admissible u z) : u.book.binnedLift = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  unfold Book.insertKey
  split
  · exact h.return0 _
  · exact h.return1 _ _
  rfl

end Erdos1020.Slice.Traces.Moments
end
end FileReduceInsert

/- Erdos1020General/ReduceAll.lean -/
section FileReduceAll
/-! The substitutions leave the true table fixed. The remaining tests use only real coordinates. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

open Certificate

/-- A lookup passes from right to left through the substitutions. For example,
the lower field first calls an upper field, then that field calls raw moments.
The final sorting step absorbs zero powers introduced by a restoration. -/
def Book.reduced (v : Book n m r) :=
  v.simplified.sorted.restore.project.rebased.binnedLift.resampled.upperFields.sorted.lowerFields.rebased.projected.sorted

theorem Admissible.reduced (h : Admissible u z) : u.book.reduced = u.book := by
  rw [Book.reduced,h.simplified,sorted_eq,h.restore,h.project,rebased_eq,h.binnedLift,
    h.resampled,h.upperFields,sorted_eq,h.lowerFields,rebased_eq,h.projected,sorted_eq]

def ArithmeticAgreement (m r : ℕ) (z : Region) (a : ArrayAt m z) :=
  ∀ v : Book ((m+1)*r-1) m r,
    Align (readAt (scores a (fun i => v.column z i.val))) 0 (v.reduced.rows z)

theorem ArithmeticAgreement.formula {a : ArrayAt m z} (e : ArithmeticAgreement m r z a) :
    Formula m r z a := by
  intro u h
  have t := e u.book
  rw [h.reduced] at t
  exact t

theorem ArithmeticAgreement.signed {a : ArrayAt m z} (e : ArithmeticAgreement m r z a)
    (d : SignData m r z a) : Signed z (m+1) r :=
  e.formula.signed d

def Numeric (z : Region) (k r : ℕ) :=
  ∃ a : ArrayAt (k-1) z, ArithmeticAgreement (k-1) r z a ∧ Nonempty (SignData (k-1) r z a)

theorem Numeric.signed {k : ℕ} (e : Numeric z k r) : Signed z k r := by
  obtain ⟨a,h,d⟩ := e
  exact ⟨a,h.formula.laws,d⟩

theorem mesh_transfer {P Q : ℕ → ℕ → Prop} (f : ∀ i j, P i j → Q i j)
    {d : Mesh} {b : Box} (h : d.each P b) : d.each Q b := by
  induction d generalizing b with
  | leaf => exact fun k r hk hr hb => f _ _ (h k r hk hr hb)
  | x a l r i j | y a l r i j =>
    obtain ⟨p,q⟩ := h
    exact ⟨i p,j q⟩

theorem claims_transfer {P Q : ℕ → ℕ → Prop} (f : ∀ i j, P i j → Q i j) {p : Plan}
    (h : Claims P p) : Claims Q p := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨fun k r hk tk hr tr => f _ _ (a k r hk tk hr tr),
    fun t ht r hr => f _ _ (b t ht r hr),
    fun i s v t ht r hr => f _ _ (c i s v t ht r hr),
    fun i s v t ht r hr => f _ _ (d i s v t ht r hr),mesh_transfer f e⟩

/-- The two remaining inputs for each piece are an identity of polynomials
in formal moment variables and the sign calculation with its enclosures. -/
structure NumericPacket : Prop where
  main : ∀ z, Claims (Numeric z) (plan z)
  three : ∀ z, ThreeClaims (Numeric z 3) (Domains.tri z)

theorem NumericPacket.packet (w : NumericPacket) : Packet where
  main z := claims_transfer (fun _ _ h => Numeric.signed h) (w.main z)
  three z := ⟨fun r a b => ((w.three z).grid r a b).signed,
    fun t ht r hr => ((w.three z).line t ht r hr).signed⟩

theorem NumericPacket.sizes (w : NumericPacket) (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  w.packet.sizes n r k hr hk

theorem NumericPacket.equality (w : NumericPacket) {k : ℕ} (hk : 3 ≤ k)
    (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  w.packet.equality hk hr pop

end Erdos1020.Slice.Traces.Moments
end
end FileReduceAll

/- Erdos1020General/ParamProduct.lean -/
section FileParamProduct
/-! Products in either reciprocal variable and the change of normalization. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def reciprocal (a : ℕ) := 1 / (a:ℝ)
def den (y d : ℝ) := 1-d*y/(1-y)
def weight (y d : ℝ) := d / den y d
def gap (m r : ℕ) :=
  (lowWeight m r-lowWeight (m+1) r) / rate ((m+1)*r-1) r

theorem rec_pos (hm : 1 ≤ m) : 0 < reciprocal m := by unfold reciprocal; positivity

theorem rec_lt (hr : 2 ≤ r) : reciprocal r < 1 := by
  rw [reciprocal,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast (show 1 < r by omega)

theorem rec_prev (hr : 2 ≤ r) :
    reciprocal (r-1) = reciprocal r/(1-reciprocal r) := by
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b := sub_pos.mpr (rec_lt hr)
  unfold reciprocal at *
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  field_simp

theorem den_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    den (reciprocal r) (failure k r) = failure k r / lowWeight k r := by
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b := sub_pos.mpr (rec_lt hr)
  have f := failure_pos hk hr
  have l := low_pos hk hr
  have e := inv_b hk hr
  unfold den reciprocal at *
  field_simp at e ⊢
  linarith only [e]

theorem den_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < den (reciprocal r) (failure k r) :=
  (den_eq hk hr).symm ▸ div_pos (failure_pos hk hr) (low_pos hk hr)

theorem weight_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    weight (reciprocal r) (failure k r) = lowWeight k r := by
  rw [weight,den_eq hk hr,div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ (failure_pos hk hr).ne'

theorem inv_rate (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1 / rate ((m+1)*r-1) r = (m:ℝ) - reciprocal r := by
  have a : 1 ≤ m*r := Nat.mul_pos (by omega) (by omega)
  rw [rate,div_div_eq_mul_div,one_mul,Nat.succ_mul,
    show m*r+r-1-r = m*r-1 by omega,Nat.cast_sub a,Nat.cast_one,Nat.cast_mul,reciprocal]
  field_simp

theorem weighted_gap (hm : 2 ≤ m) (hr : 2 ≤ r) :
    gap m r = ((m:ℝ)-reciprocal r) * (failure m r - failure (m+1) r) /
      (den (reciprocal r) (failure (m+1) r)*den (reciprocal r) (failure m r)) := by
  have a := den_pos hm hr
  have b := den_pos (by omega : 2 ≤ m+1) hr
  rw [gap,div_eq_mul_one_div,inv_rate hm hr,← weight_eq hm hr,
    ← weight_eq (by omega : 2 ≤ m+1) hr,weight,weight]
  field_simp
  unfold den
  ring

def varyingRank (k : ℕ) (y : ℝ) :=
  ∏ i ∈ range (k-1), (1-1/((k:ℝ)-(i+1)*y))

def varyingRows (x : ℝ) (r : ℕ) :=
  ∏ i ∈ range r, (1-1/((r:ℝ)+i*x))

theorem fixed_marks (hm : 1 ≤ m) (hr : 2 ≤ r) :
    varyingRank (m+1) (reciprocal r) = failure (m+1) r := by
  rw [← inv_inv (failure _ _),← one_div (failure (m+1) r),by_marks hm hr,← prod_inv_distrib,
    varyingRank,Nat.add_sub_cancel]
  refine prod_congr rfl fun i hi => ?_
  have h := Weights.denom hm hr (mem_range.mp hi)
  have h' : 0 < ((m:ℝ)+1)*r-(i+1) := by linarith
  rw [Nat.cast_add,Nat.cast_one,reciprocal,ratioM,inv_div]
  rw [show (m:ℝ)+1-(i+1)*(1/(r:ℝ)) = ((m+1)*r-(i+1))/(r:ℝ) by field_simp]
  field_simp
  ring

theorem fixed_rank (hm : 1 ≤ m) (hr : 2 ≤ r) :
    varyingRows (reciprocal m) r = failure (m+1) r := by
  rw [← inv_inv (failure _ _),← one_div (failure (m+1) r),by_rank hm hr,← prod_inv_distrib,varyingRows]
  refine prod_congr rfl fun i _ => ?_
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [reciprocal,ratio,inv_div]
  rw [show (r:ℝ)+i*(1/(m:ℝ)) = (m*r+i)/(m:ℝ) by field_simp]
  field_simp
  ring

end Erdos1020.Slice.Parameters
end
end FileParamProduct

/- Erdos1020General/ParamLine.lean -/
section FileParamLine
/-! Stable evaluation of the adjacent weights, including the divided difference at small x. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def step (x : ℝ) (r i : ℕ) :=
  let u := (r:ℝ)+i*x
  (i:ℝ) / ((u-1)*(u-r*x))

def quotient (x : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => quotient x r i + (1+x^2*quotient x r i)*step x r i

theorem step_eq (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) :
    (reciprocal m)^2*step (reciprocal m) r i = shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have d : 0 < ((m:ℝ)-1)*r+i := by positivity
  have e : 0 < (m:ℝ)*(r-1)+i := by positivity
  simp only [step,shift,reciprocal]
  rw [show (r:ℝ)+i*(1/(m:ℝ))-1 = (m*(r-1)+i)/(m:ℝ) by field_simp; ring,
    show (r:ℝ)+i*(1/(m:ℝ))-r*(1/(m:ℝ)) = ((m-1)*r+i)/(m:ℝ) by field_simp; ring]
  field_simp

theorem quotient_prod (x : ℝ) (r n : ℕ) :
    1+x^2*quotient x r n = ∏ i ∈ range n, (1+x^2*step x r i) := by
  induction n with
  | zero => simp [quotient]
  | succ n ih =>
    rw [prod_range_succ,← ih,quotient]
    ring

theorem quotient_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    failure (m+1) r * (1+(reciprocal m)^2*quotient (reciprocal m) r r) = failure m r := by
  rw [quotient_prod]
  simp only [step_eq hm hr]
  rw [← shifted hm hr,mul_div_cancel₀ _ (failure_pos (by omega) hr).ne']

def pack (x y d D p : ℝ) :=
  (weight y d, weight y D, (1-x*y)*x*p / (den y d*den y D))

def targetPair (m r : ℕ) := (lowWeight (m+1) r,lowWeight m r,gap m r)

theorem pack_eq (hm : 2 ≤ m) (hr : 2 ≤ r) {p : ℝ}
    (hp : failure m r-failure (m+1) r = (reciprocal m)^2*p) :
    pack (reciprocal m) (reciprocal r) (failure (m+1) r) (failure m r) p =
      targetPair m r := by
  rw [pack,targetPair,weight_eq hm hr,weight_eq (by omega : 2 ≤ m+1) hr,weighted_gap hm hr,hp]
  congr 2
  rw [reciprocal]
  field_simp

def pairAtX (x : ℝ) (r : ℕ) :=
  let d := varyingRows x r
  let q := quotient x r r
  pack x (reciprocal r) d (d*(1+x^2*q)) (d*q)

def bAtY (y : ℝ) (k : ℕ) := weight y (varyingRank k y)

def pairAtY (y : ℝ) (m : ℕ) :=
  let b := bAtY y (m+1)
  let B := bAtY y m
  (b,B,(B-b)*((m:ℝ)-y))

theorem pairAtX_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    pairAtX (reciprocal m) r = targetPair m r := by
  have e := quotient_eq hm hr
  simp only [pairAtX,fixed_rank (by omega : 1 ≤ m) hr,e]
  apply pack_eq hm hr
  linarith only [e]

theorem bAtY_eq (hk : 2 ≤ k) (hr : 2 ≤ r) : bAtY (reciprocal r) k = lowWeight k r := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [bAtY,fixed_marks (by omega) hr,weight_eq hk hr]

theorem pairAtY_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    pairAtY (reciprocal r) m = targetPair m r := by
  simp only [pairAtY,bAtY_eq (by omega : 2 ≤ m+1) hr,bAtY_eq hm hr,targetPair,gap,
    ← inv_rate hm hr,← div_eq_mul_one_div]

end Erdos1020.Slice.Parameters
end
end FileParamLine

/- Erdos1020General/ParamDirect.lean -/
section FileParamDirect
/-! The telescoping update for the other line checker and the point formula. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def left (x y : ℝ) (i : ℕ) := 1 - y/(1+x*y*i)
def right (x y : ℝ) (i : ℕ) := 1 - y*(1-x)/(1-x+x*y*i)
def offset (x y : ℝ) (i : ℕ) :=
  y*y*i / ((1+x*y*i)*(1-x+x*y*i))

def crossed (x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => crossed x y j * right x y j + (∏ i ∈ range j, left x y i) * offset x y j

theorem single (hx : 0 ≤ x) (tx : x < 1) (hy : 0 ≤ y) (i : ℕ) :
    right x y i - left x y i = x^2*offset x y i := by
  have a : 0 < 1-x := by linarith
  rw [right,left,offset]
  field_simp
  ring

theorem cross_eq (hx : 0 ≤ x) (tx : x < 1) (hy : 0 ≤ y) (j : ℕ) :
    (∏ i ∈ range j, right x y i) - (∏ i ∈ range j, left x y i) = x^2*crossed x y j := by
  induction j with
  | zero => simp [crossed]
  | succ j ih =>
    rw [prod_range_succ,prod_range_succ,crossed]
    linear_combination right x y j * ih + (∏ i ∈ range j, left x y i) * single hx tx hy j

theorem left_eq (hr : 2 ≤ r) (x : ℝ) :
    (∏ i ∈ range r, left x (reciprocal r) i) = varyingRows x r := by
  refine prod_congr rfl fun i _ => ?_
  rw [left,reciprocal,
    show 1+x*(1/(r:ℝ))*i = (r+i*x)/(r:ℝ) by field_simp,
    div_div_div_comm,div_self (by positivity : (r:ℝ) ≠ 0),div_one]

theorem right_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (∏ i ∈ range r, right (reciprocal m) (reciprocal r) i) = failure m r := by
  have a := fixed_rank (by omega : 1 ≤ m-1) hr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m),rec_prev hm,← left_eq hr] at a
  rw [← a]
  refine prod_congr rfl fun i _ => ?_
  have h := sub_pos.mpr (rec_lt hm)
  rw [right,left,div_mul_eq_mul_div,div_mul_eq_mul_div,
    show (1:ℝ)+reciprocal m*reciprocal r*i/(1-reciprocal m) =
      (1-reciprocal m+reciprocal m*reciprocal r*i)/(1-reciprocal m)
        by rw [add_div,div_self h.ne'],div_div_eq_mul_div]

def telescoped (x y : ℝ) (r : ℕ) :=
  pack x y (∏ i ∈ range r, left x y i) (∏ i ∈ range r, right x y i) (crossed x y r)

theorem telescoped_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    telescoped (reciprocal m) (reciprocal r) r = targetPair m r := by
  have hx := rec_pos (by omega : 1 ≤ m)
  have hy := rec_pos (by omega : 1 ≤ r)
  have e := cross_eq hx.le (rec_lt hm) hy.le r
  rw [right_eq hm hr,left_eq hr,fixed_rank (by omega) hr] at e
  rw [telescoped,left_eq hr,fixed_rank (by omega) hr,right_eq hm hr]
  exact pack_eq hm hr e

def smallerChoice (n a b : ℕ) :=
  (((n-max a b).choose (min a b) : ℕ):ℝ)/n.choose (min a b)

theorem smallerChoice_eq (room : m+r ≤ n) :
    smallerChoice n m r = (((n-m).choose r : ℕ):ℝ)/n.choose r := by
  unfold smallerChoice
  rcases Nat.le_total r m with h|h
  · rw [max_eq_left h,min_eq_right h]
  rw [max_eq_right h,min_eq_left h]
  simpa only [inv_div] using congrArg Inv.inv (exchange room).symm

theorem point_weight (hm : 1 ≤ m) (hr : 2 ≤ r) :
    weight (reciprocal r) (smallerChoice ((m+1)*r-1) m r) = lowWeight (m+1) r := by
  have room : m+r ≤ (m+1)*r-1 := by
    have := Nat.mul_le_mul_left m hr
    rw [Nat.succ_mul]
    omega
  rw [smallerChoice_eq room]
  exact weight_eq (by omega) hr

end Erdos1020.Slice.Parameters
end
end FileParamDirect

/- Erdos1020General/ParamTangent.lean -/
section FileParamTangent
/-! Elementary local error for the polynomial approximation to minus log(1-x). -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def series (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, x^(i+1)/((i:ℝ)+1)

theorem power_linear (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) :
    |y^(n+1)-x^(n+1)-((n:ℝ)+1)*x^n*(y-x)| ≤
      ((n:ℝ)+1)*n*(y-x)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := y^(n+1)-x^(n+1)-((n:ℝ)+1)*x^n*(y-x)
    have a : |y*e| ≤ ((n:ℝ)+1)*n*(y-x)^2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans ih
    have b : |((n:ℝ)+1)*x^n*(y-x)^2| ≤ ((n:ℝ)+1)*(y-x)^2 := by
      rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),
        abs_of_nonneg (sq_nonneg (y-x))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hx)) (sq_nonneg _)
    rw [Nat.cast_succ,show y^(n+1+1)-x^(n+1+1)-((n:ℝ)+1+1)*x^(n+1)*(y-x) =
      y*e + ((n:ℝ)+1)*x^n*(y-x)^2 by unfold e; ring]
    exact (abs_add_le _ _).trans ((add_le_add a b).trans (by nlinarith [sq_nonneg (y-x)]))

theorem series_linear (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) :
    |series n y - series n x - (∑ i ∈ range n, x^i)*(y-x)| ≤ (n:ℝ)^2*(y-x)^2 := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have e := power_linear hx hy n
    have p : 0 < (n:ℝ)+1 := by positivity
    have h : |y^(n+1)/((n:ℝ)+1) - x^(n+1)/((n:ℝ)+1) - x^n*(y-x)| ≤
        (n:ℝ)*(y-x)^2 := by
      rw [show y^(n+1)/((n:ℝ)+1) - x^(n+1)/((n:ℝ)+1) - x^n*(y-x) =
          (y^(n+1) - x^(n+1) - ((n:ℝ)+1)*x^n*(y-x))/((n:ℝ)+1) by field_simp,
        abs_div,abs_of_pos p,div_le_iff₀ p]
      exact e.trans (le_of_eq (by ring))
    simp only [series,sum_range_succ,Nat.cast_succ] at ih ⊢
    have e' := (abs_add_le _ _).trans (add_le_add ih h)
    rw [← add_mul] at e'
    convert e'.trans (mul_le_mul_of_nonneg_right
      (by nlinarith : (n:ℝ)^2+n ≤ ((n:ℝ)+1)^2) (sq_nonneg _)) using 2
    ring

theorem log_linear (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    |Real.log (1-y) - Real.log (1-x) + (y-x)/(1-x)| ≤ 4*(y-x)^2 := by
  have a : 1/2 ≤ 1-x := by linarith [le_abs_self x]
  have b : 1/2 ≤ 1-y := by linarith [le_abs_self y]
  have px : 0 < 1-x := by linarith
  have py : 0 < 1-y := by linarith
  have p := div_pos py px
  rw [← Real.log_div py.ne' px.ne']
  refine abs_le.mpr ⟨?_,?_⟩
  · have c : (y-x)^2/((1-y)*(1-x)) ≤ 4*(y-x)^2 := by
      rw [div_le_iff₀ (by positivity),mul_comm 4,mul_assoc]
      exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have d : 1-((1-y)/(1-x))⁻¹ + (y-x)/(1-x) = -((y-x)^2/((1-y)*(1-x))) := by
      field_simp
      ring
    linarith only [c,d,Real.one_sub_inv_le_log_of_pos p]
  have d : (1-y)/(1-x)-1+(y-x)/(1-x) = 0 := by field_simp; ring
  linarith only [d,Real.log_le_sub_one_of_pos p,sq_nonneg (y-x)]

end Erdos1020.Slice.Parameters
end
end FileParamTangent

/- Erdos1020General/ParamLog.lean -/
section FileParamLog
/-! Bisect the interval to dispose of the quadratic local error. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

theorem bisect (f : ℝ → ℝ) (M C D : ℝ) (step : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M →
    |f b - f a| ≤ C * (b-a)^2 + D * |b-a|) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |f y-f x| ≤ D * |y-x| := by
  have refine_bound (n : ℕ) (u v : ℝ) (a : |u| ≤ M) (b : |v| ≤ M) :
      |f v-f u| ≤ (1/2:ℝ)^n * C * (v-u)^2 + D*|v-u| := by
    induction n generalizing u v with
    | zero => simpa only [pow_zero,one_mul] using step u v a b
    | succ n ih =>
      have c : |(u+v)/2| ≤ M := by
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith [abs_add_le u v]
      have h := (abs_sub_le (f v) (f ((u+v)/2)) (f u)).trans
        (add_le_add (ih _ _ c b) (ih _ _ a c))
      rw [show v-(u+v)/2 = (v-u)/2 by ring,show (u+v)/2-u = (v-u)/2 by ring,
        abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
      rw [pow_succ]
      exact h.trans (le_of_eq (by ring))
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have e := ge_of_tendsto' (((p.mul_const C).mul_const ((y-x)^2)).add_const (D*|y-x|))
    (fun n => refine_bound n x y hx hy)
  simpa only [zero_mul,zero_add] using e

def remainder (n : ℕ) (x : ℝ) := Real.log (1-x) + series n x

theorem log_step {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (n : ℕ) :
    |remainder n b - remainder n a| ≤
      (4+(n:ℝ)^2) * (b-a)^2 + 2*(1/2:ℝ)^n * |b-a| := by
  have p : 0 < 1-a := by linarith [le_abs_self a]
  have e := geom_sum_mul_neg a n
  have h : (∑ i ∈ range n, a^i) = (1-a^n)/(1-a) := (eq_div_iff p.ne').mpr e
  have t := (abs_add_le _ _).trans (add_le_add (log_linear ha hb)
    (series_linear (by linarith : |a| ≤ 1) (by linarith : |b| ≤ 1) n))
  have l : |a^n/(1-a)*(b-a)| ≤ 2*(1/2:ℝ)^n * |b-a| := by
    rw [abs_mul,abs_div,abs_pow,abs_of_pos p]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_iff₀ p]
    refine (pow_le_pow_left₀ (abs_nonneg a) ha n).trans ?_
    rw [mul_comm 2,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith [le_abs_self a])
  rw [← add_mul] at t
  convert (abs_sub _ _).trans (add_le_add t l) using 2
  rw [remainder,remainder,h]
  ring

theorem log_remainder (h : |x| ≤ 1/2) (n : ℕ) :
    |remainder n x| ≤ 2*(1/2:ℝ)^n * |x| := by
  have a : remainder n 0 = 0 := by simp [remainder,series]
  have t := bisect (remainder n) (1/2) (4+(n:ℝ)^2) (2*(1/2:ℝ)^n)
      (fun a b ha hb => log_step ha hb n) (show |(0:ℝ)| ≤ 1/2 by norm_num) h
  simpa only [a,sub_zero] using t

theorem series_limit (h : |x| ≤ 1/2) :
    Tendsto (fun n => series n x) atTop (𝓝 (-Real.log (1-x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have q : Tendsto (fun n : ℕ => 2*(1/2:ℝ)^n*|x|) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (p.const_mul 2).mul_const |x|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
    (fun n => norm_nonneg _) (fun n => ?_)
  rw [Real.norm_eq_abs,sub_neg_eq_add,add_comm]
  exact log_remainder h n

end Erdos1020.Slice.Parameters
end
end FileParamLog
