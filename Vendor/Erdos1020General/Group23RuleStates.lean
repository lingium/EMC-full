module

public import Vendor.Erdos1020General.Group22MomentSign

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/RuleStates.lean -/
section FileRuleStates
/-! The fifteen whole-slice state matrices in certificate order. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def mon (p : List ℕ) (w : ℝ := 1) : LocalTerm := ⟨0,.plain p,w⟩
def fld (c : Charge) : LocalTerm := ⟨0,.field c,1⟩
def powTest (p : List ℕ) (w : ℝ := 1) : Plain := ⟨0,p,w⟩

def Book.extended (v : Book n m r) : Fin 20 → LocalTerm :=
  ![mon [],mon [1],mon [1,1],mon [1,1,1],mon [1,2],mon [2],mon [3],fld .U,fld .J,
    mon [] v.e,mon [] v.energy,mon [1] v.e,mon [1] v.energy,
    mon [2] v.e,mon [2] v.energy,mon [1,1] v.e,mon [1,1] v.energy,
    mon [1,1,1,1],mon [] (v.S 3),mon [] (v.S 4)]

def fourth : Fin 14 → LocalTerm :=
  ![mon [],mon [1],mon [1,1],mon [1,1,1],mon [1,1,1,1],mon [1,1,2],
    mon [1,2],mon [1,3],mon [2],mon [2,2],mon [3],mon [4],fld .U,fld .J]

def Book.support (v : Book n m r) : Fin 6 → Plain :=
  ![powTest [],powTest [1],powTest [2],powTest [1,1],powTest [] v.e,powTest [] v.energy]

def Book.stateTests (v : Book n m r) : List Sheet :=
  [v.localBlock .w .whole v.extended,v.localBlock .w .whole fourth,
   v.localBlock .v .whole v.extended,v.localBlock .v .whole fourth,
   v.localBlock .d .whole v.extended,v.localBlock .d .whole fourth,
   v.localBlock .h .whole v.extended,v.localBlock .h .whole fourth,
   v.localBlock .q .whole v.extended,v.localBlock .q .whole fourth,
   v.paidBlock .w .whole v.support,v.smallBlock .w .whole v.support,
   v.paidBlock .v .whole v.support,v.smallBlock .v .whole v.support,
   v.bottomBlock .whole v.support]

def Book.caps (v : Book n m r) : List ℝ := [v.capTest .w,v.capTest .v]

theorem Admissible.stateTests (h : Admissible u z) : ∀ a ∈ u.book.stateTests, a.holds := by
  obtain ⟨w0,w1⟩ := h.upperBlocks .w (Or.inl rfl) .whole u.book.support
  obtain ⟨v0,v1⟩ := h.upperBlocks .v (Or.inr rfl) .whole u.book.support
  simp only [Book.stateTests,List.forall_mem_cons,List.not_mem_nil,false_implies,h.localBlock,
    w0,w1,v0,v1,h.bottomBlock,true_and]
  exact fun _ => trivial

theorem Admissible.capTests (h : Admissible u z) : ∀ a ∈ u.book.caps, 0 ≤ a := by
  simp only [Book.caps,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨h.capTest .w (Or.inl rfl),h.capTest .v (Or.inr rfl),fun _ => trivial⟩

def stateRows (n m r : ℕ) (_z : Region) (v : Book n m r) : List ℝ :=
  v.caps ++ package v.stateTests

theorem sizes_state (n m r : ℕ) (z : Region) (v : Book n m r) :
    (stateRows n m r z v).length = 1682 := by
  rw [stateRows,List.length_append,package_size]
  change 2 + Certificate.extent [20,14,20,14,20,14,20,14,20,14,6,6,6,6,6] = 1682
  decide +kernel

end Erdos1020.Slice.Traces.Moments
end
end FileRuleStates

/- Erdos1020General/RuleBins.lean -/
section FileRuleBins
/-! The tests on zero, one and several marked labels. Lower tests select the smaller row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.q (v : Book n m r) := v.mark 1 / ((m:ℝ) * kap n r)

def Book.traceList (v : Book n m r) : Fin 14 → LocalTerm :=
  ![mon [],mon [] v.q,mon [] (v.q^2),mon [] v.e,mon [] v.energy,mon [] (v.mark 2),
    mon [] (v.get .z0),mon [] (v.get .z1),mon [1],mon [1] v.q,mon [2],mon [1,1],fld .U,fld .J]

def Book.markList (v : Book n m r) : Fin 18 → LocalTerm :=
  ![mon [],mon [] v.q,mon [] (v.q^2),mon [] v.e,mon [] v.energy,mon [] (v.mark 2),
    mon [] (v.get .z0),mon [] (v.get .z1),mon [1],mon [1] v.q,mon [2],mon [1,1],fld .U,fld .J,
    ⟨1,.plain [],v.q⟩,⟨1,.plain [],1⟩,⟨2,.plain [],1⟩,⟨1,.plain [1],1⟩]

def Book.tracePay (v : Book n m r) : Fin 7 → Plain :=
  ![powTest [],powTest [] v.q,powTest [] v.e,powTest [] v.energy,
    powTest [] (v.get .z0),powTest [] (v.get .z1),powTest [1]]

def Book.markPay (v : Book n m r) : Fin 8 → Plain :=
  ![powTest [],powTest [] v.q,powTest [] v.e,powTest [] v.energy,
    powTest [] (v.get .z0),powTest [] (v.get .z1),powTest [1],⟨1,[],1⟩]

def onlyOne : Fin 1 → Plain := ![powTest []]

def Book.traceScalars (v : Book n m r) : List ℝ :=
  [(v.paidBlock .w .other onlyOne).cell (0 : Fin 1) (0 : Fin 1),
   (v.paidBlock .v .other onlyOne).cell (0 : Fin 1) (0 : Fin 1),
   (v.bottomBlock .other onlyOne).cell (0 : Fin 1) (0 : Fin 1)]

def Book.traceTests (v : Book n m r) : List Sheet :=
  [v.localBlock .w (.fixed 0) v.traceList,v.paidBlock .w (.fixed 0) v.tracePay,
   v.localBlock .w (.fixed 1) v.markList,v.paidBlock .w (.fixed 1) v.markPay,
   v.localBlock .w .other v.traceList,
   v.localBlock .v (.fixed 0) v.traceList,v.paidBlock .v (.fixed 0) v.tracePay,
   v.localBlock .v (.fixed 1) v.markList,v.paidBlock .v (.fixed 1) v.markPay,
   v.localBlock .v .other v.traceList,
   v.localBlock .d (.fixed 0) v.traceList,v.localBlock .d (.fixed 1) v.markList,
   v.localBlock .d .other v.traceList,
   v.localBlock .h (.fixed 0) v.traceList,v.bottomBlock (.fixed 0) v.tracePay,
   v.localBlock .h (.fixed 1) v.markList,v.bottomBlock (.fixed 1) v.markPay,
   v.localBlock .h .other v.traceList,
   v.localBlock .q (.fixed 0) v.traceList,v.localBlock .q (.fixed 1) v.markList,
   v.localBlock .q .other v.traceList]

theorem scalar_entry {f : Fin 1 → Fin 1 → ℝ} (h : Positive f) : 0 ≤ f 0 0 := by
  simpa [form] using h (fun _ => 1)

theorem Admissible.traceScalars (h : Admissible u z) : ∀ a ∈ u.book.traceScalars, 0 ≤ a := by
  simp only [Book.traceScalars,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨scalar_entry (h.upperBlocks .w (Or.inl rfl) .other onlyOne).1,
    scalar_entry (h.upperBlocks .v (Or.inr rfl) .other onlyOne).1,
    scalar_entry (h.bottomBlock .other onlyOne),fun _ => trivial⟩

theorem Admissible.traceTests (h : Admissible u z) : ∀ a ∈ u.book.traceTests, a.holds := by
  have p {d : ℕ} (t : Zone) (F : Fin d → Plain) :=
    (h.upperBlocks .w (Or.inl rfl) t F).1
  have q {d : ℕ} (t : Zone) (F : Fin d → Plain) :=
    (h.upperBlocks .v (Or.inr rfl) t F).1
  simp only [Book.traceTests,List.forall_mem_cons,List.not_mem_nil,false_implies,
    h.localBlock,p,q,h.bottomBlock,true_and]
  exact fun _ => trivial

def traceRows (n m r : ℕ) (_z : Region) (v : Book n m r) : List ℝ :=
  v.traceScalars ++ package v.traceTests

theorem sizes_trace (n m r : ℕ) (z : Region) (v : Book n m r) :
    (traceRows n m r z v).length = 2100 := by
  rw [traceRows,List.length_append,package_size]
  change 3 + Certificate.extent
    [14,7,18,8,14,14,7,18,8,14,14,18,14,14,7,18,8,14,14,18,14] = 2100
  decide +kernel

end Erdos1020.Slice.Traces.Moments
end
end FileRuleBins

/- Erdos1020General/RuleRestore.lean -/
section FileRuleRestore
/-! The covariance before projection must use the same threshold bit in both features. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.crossRow (v : Book n m r) (p q : List ℕ) :=
  Sampling.total (divide q) fun a => 1/(r:ℝ) * v.insertRaw (p++a.1) a.2.sum

theorem Admissible.crossRow (h : Admissible u z) (p q : List ℕ) :
    u.book.crossRow p q =
      JointAvg r (fun X Y => u.H Y * (monomial u.c q X * monomial u.c p Y)) := by
  have hr := h.frame.hr
  have a : 1/(r:ℝ)*r = 1 := by field_simp
  have b := joint_change u.c (by omega : 1 ≤ r) q 0
    (fun _ Y => u.H Y * monomial u.c p Y)
  simp only [pow_zero,mul_one,zero_add] at b
  rw [Book.crossRow,← show JointAvg r (fun X Y => u.H Y * monomial u.c p Y * monomial u.c q X) =
    JointAvg r (fun X Y => u.H Y * (monomial u.c q X * monomial u.c p Y)) from
    JointAvg.congr (fun _ _ _ _ => by ring),b]
  refine total_congr _ fun t _ => ?_
  rw [h.insert_raw,← mul_assoc,a,one_mul,Setup.slot]
  refine JointAvg.congr fun X _ Y _ => ?_
  simp only [Setup.factor,Bool.false_eq_true,↓reduceIte,mono_append]
  ring

def Book.product (v : Book n m r) (p q : List ℕ) : Mode → Mode → ℝ
  | .hit, .hit => v.raw .h (p++q)
  | .hit, _ => v.crossRow p q
  | _, .hit => v.crossRow q p
  | .tested, .tested => v.raw .w (p++q) + (upWeight m r)^2*v.raw .v (p++q)
  | .tested, .plain | .plain, .tested => v.raw .t (p++q)
  | .plain, .plain => v.raw .p (p++q)

def Setup.useFlag (u : Setup n m r) (a : Mode) (p : List ℕ) :=
  (a.toDirection (monomial u.c p)).onFlag m r u.G

theorem Admissible.product (h : Admissible u z) (p q : List ℕ) (a b : Mode) :
    u.book.product p q a b = productMean r u.H (u.useFlag a p) (u.useFlag b q) := by
  have hr : 1 ≤ r := by have := h.frame.hr; omega
  cases a <;> cases b <;>
    simp only [Book.product,Setup.useFlag,Mode.toDirection,Direction.onFlag]
  · rw [read_raw,product_eq]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp only [Tag.value,Tag.choose,Tag.lower,plain,toss,Bool.false_eq_true,↓reduceIte,mono_append]
    ring
  · rw [read_raw,product_eq]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp only [Tag.value,Tag.choose,Tag.lower,plain,toss,tested,bit,Score,Bool.false_eq_true,
      ↓reduceIte,mono_append]
    ring
  · rw [h.crossRow,product_eq]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp [plain,toss,hit,bit]
  · rw [read_raw,product_eq]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp only [Tag.value,Tag.choose,Tag.lower,plain,toss,tested,bit,Score,Bool.false_eq_true,
      ↓reduceIte,mono_append]
    ring
  · rw [read_raw,read_raw,← JointAvg.scale,← JointAvg.add,product_test h.line.toPair hr]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp only [Tag.value,Tag.choose,Tag.lower,Bool.false_eq_true,↓reduceIte,mono_append]
    ring
  · rw [h.crossRow,product_both h.line.toPair hr]
  · rw [h.crossRow,product_comm,product_eq]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp [plain,toss,hit,bit]
  · rw [h.crossRow,product_comm,product_both h.line.toPair hr]
  · rw [h_raw _ _ h.frame.within.le,product_hit h.frame.within.le]
    simp only [mono_append]

def Book.jointProduct (v : Book n m r) (i j : Fin 12) :=
  v.product (code i).2 (code j).2 (code i).1 (code j).1

theorem flag_code (u : Setup n m r) (i : Fin 12) :
    u.useFlag (code i).1 (code i).2 = jointFlags m r u.G u.H i := by
  rw [Setup.useFlag,code_eq]
  rfl

theorem Admissible.jointProduct (h : Admissible u z) (i j : Fin 12) :
    u.book.jointProduct i j =
      productMean r u.H (jointFlags m r u.G u.H i) (jointFlags m r u.G u.H j) := by
  rw [Book.jointProduct,h.product,flag_code,flag_code]

end Erdos1020.Slice.Traces.Moments
end
end FileRuleRestore

/- Erdos1020General/RuleJoint.lean -/
section FileRuleJoint
/-! Three joint matrices in the indicated subsets of the twelve features. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ}

abbrev Array2 (d : ℕ) := Fin d → Fin d → ℝ

def spectrum (n r : ℕ) (C W : Array2 d) : List Sheet :=
  [⟨d,fun i j => W i j + lo r (n-r)*C i j⟩,
   ⟨d,fun i j => hi r (n-r)*C i j - W i j⟩]

theorem spectrum_pos {C W : Array2 d}
    (h : Positive (fun i j => W i j + lo r (n-r)*C i j) ∧
      Positive (fun i j => hi r (n-r)*C i j - W i j)) :
    ∀ a ∈ spectrum n r C W, a.holds := by
  simp only [spectrum,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨h.1,h.2,fun _ => trivial⟩

def Book.jointR (v : Book n m r) (i j : Fin 9) :=
  let p := keepBand i
  let q := keepBand j
  v.jointProduct p q - v.raw (coded p) (code p).2 * v.raw (coded q) (code q).2 - v.first p q

def Book.jointW (v : Book n m r) (i j : Fin 9) :=
  v.move (keepBand i) (keepBand j) - v.first (keepBand i) (keepBand j)

def Book.jointTests (v : Book n m r) : List Sheet :=
  ⟨11,fun i j => v.first (keepLinear i) (keepLinear j)⟩ :: spectrum n r v.jointR v.jointW

theorem Admissible.jointR (h : Admissible u z) : u.book.jointR =
    jointResidual r u.H (fun i => jointFlags m r u.G u.H (keepBand i))
      (fun i => jointRows m r u.G u.H (keepBand i)) := by
  ext i j
  simp only [Book.jointR,h.jointProduct,code_mean,read_first,jointResidual]

theorem Admissible.jointW (h : Admissible u z) :
    u.book.jointW = W r (fun i => jointRows m r u.G u.H (keepBand i)) := by
  ext i j
  simp only [Book.jointW,h.read_move,read_first,W]

theorem Admissible.jointTests (h : Admissible u z) : ∀ a ∈ u.book.jointTests, a.holds := by
  rw [Book.jointTests,List.forall_mem_cons,h.jointR,h.jointW]
  refine ⟨?_,spectrum_pos (h.frame.joint_tests h.line.toPair)⟩
  simp only [Sheet.holds,read_first]
  exact joint_first m r u.G u.H

def jointRowsList (n m r : ℕ) (_z : Region) (v : Book n m r) : List ℝ := package v.jointTests

theorem sizes_joint (n m r : ℕ) (z : Region) (v : Book n m r) :
    (jointRowsList n m r z v).length = 156 := by
  rw [jointRowsList,package_size]
  change Certificate.extent [11,9,9] = 156
  decide +kernel

end Erdos1020.Slice.Traces.Moments
end
end FileRuleJoint

/- Erdos1020General/RuleBase.lean -/
section FileRuleBase
/-! The base covariance and first harmonic, including the inflated lower-row variance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def liftVar :=
  (1-1/(r:ℝ))*(1-xParam m*(1/(r:ℝ)))*v.h*(1-v.h)

def baseC : Array2 2 :=
  ![![v.g*(1-v.g),v.h*(1-v.g)],![v.h*(1-v.g),v.liftVar]]

def crossTerm :=
  (lowWeight (m+1) r * v.raw .w [1] - lowWeight m r * v.get .h1)/upWeight m r

def topTerm :=
  (lowWeight (m+1) r^2*v.energy - 2*upWeight m r*lowWeight m r*v.crossTerm -
    lowWeight m r^2*v.get .h1)/upWeight m r^2

def baseL : Array2 2 :=
  ![![v.topTerm,v.crossTerm],![v.crossTerm,v.get .h1]]

def baseR (i j : Fin 2) := v.baseC i j - v.baseL i j

def totalEnergy :=
  upWeight m r^2*(v.g*(1-v.g)) + 2*upWeight m r*lowWeight m r*(v.h*(1-v.g)) +
    lowWeight m r^2*v.liftVar - lowWeight (m+1) r^2*v.energy

def firstEnergy :=
  lowWeight (m+1) r^2*v.energy - 3/400*xParam m - 11/100*v.e

def baseScalars := [v.totalEnergy,v.crossTerm,v.firstEnergy]
def cliqueScalar := v.h - 33/125

end Book

theorem read_h1 (u : Setup n m r) :
    u.book.get .h1 = linearGram r (nested (r-1) u.H) (nested (r-1) u.H) := rfl

theorem read_linear (u : Setup n m r) :
    u.book.raw .w [1] = ip r (nested (r-1) u.H) (lin u.c) := by
  rw [row_mean]
  refine avg_congr fun X _ => ?_
  rw [Setup.row,mono_single]
  simp only [power,lin,pow_one]

theorem read_cross (u : Setup n m r) (p : Frame m r u.M u.T) :
    u.book.crossTerm = linearGram r (ind u.G) (nested (r-1) u.H) := by
  rw [Book.crossTerm,read_linear,read_h1]
  exact (p.base_cross _ _).symm

theorem read_top (u : Setup n m r) (p : Frame m r u.M u.T) :
    u.book.topTerm = linearGram r (ind u.G) (ind u.G) := by
  rw [Book.topTerm,read_cross u p,read_h1,read_energy]
  exact (p.base_top _ _).symm

theorem Admissible.baseL (h : Admissible u z) : u.book.baseL =
    fun i j => linearGram r (active r u.G u.H i) (active r u.G u.H j) := by
  rw [Book.baseL,read_cross _ h.frame,read_top _ h.frame,read_h1]
  -- Lean 4.36. Supply the transposed entry before trying reflexivity.
  funext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact comm (space r (Fin n)) (linPart r (ind u.G)) (linPart r (nested (r-1) u.H))
  · rfl

theorem Admissible.liftVar (h : Admissible u z) :
    u.book.liftVar = liftedVar m r u.H := by rw [Book.liftVar,h.read_h,liftedVar]

theorem Admissible.baseC (h : Admissible u z) : u.book.baseC = fun i j =>
    if i = 1 ∧ j = 1 then liftedVar m r u.H else cov r (active r u.G u.H i) (active r u.G u.H j) := by
  rw [Book.baseC,h.read_g,h.read_h,h.liftVar,← cov_self,← h.frame.cov_base h.line.toPair]
  funext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · change cov r (ind u.G) (nested (r-1) u.H) = cov r (nested (r-1) u.H) (ind u.G)
    rw [cov,cov,mul_comm,ip,ip,comm]
  · rfl

theorem Admissible.baseR (h : Admissible u z) :
    u.book.baseR = newVar r (active r u.G u.H) 1 (liftedVar m r u.H) := by
  ext i j
  rw [Book.baseR,h.baseC,h.baseL,newVar]

theorem Admissible.totalEnergy (h : Admissible u z) : 0 ≤ u.book.totalEnergy := by
  rw [Book.totalEnergy,h.read_g,h.read_h,h.liftVar,read_energy]
  exact sub_nonneg.mpr (h.frame.base_energy h.line.toPair)

theorem Admissible.estimates (h : Admissible u z) :
    0 ≤ u.book.firstEnergy ∧ 0 ≤ u.book.cliqueScalar := by
  rw [Book.firstEnergy,Book.cliqueScalar,read_energy,read_e,h.read_h]
  change 0 ≤ lowWeight (m+1) r^2 * Slice.energy m r u.G u.H -
      3/400*xParam m - 11/100*excess r u.G u.H ∧ _
  have hr := h.frame.hr
  have hn := h.frame.ground
  rcases h.frame.hm.eq_or_lt with e|e
  · subst m
    obtain ⟨_,_,a,_,_,b⟩ := Ordered.density_energy h.loss hr hn
    norm_num [xParam]
    constructor <;> linarith only [a,b]
  exact ⟨by linarith only [h.loss.coarse e hr hn h.previous.rows],
    sub_nonneg.mpr (h.loss.clique_gap e hr hn h.previous.rows).1.le⟩

theorem Admissible.baseScalars (h : Admissible u z) : ∀ a ∈ u.book.baseScalars, 0 ≤ a := by
  have hr := h.frame.hr
  simp only [Book.baseScalars,List.forall_mem_cons,List.not_mem_nil,false_implies]
  rw [read_cross _ h.frame]
  exact ⟨h.totalEnergy,h.line.toPair.cross (by omega) h.frame.within,h.estimates.1,
    fun _ => trivial⟩

end Erdos1020.Slice.Traces.Moments
end
end FileRuleBase

/- Erdos1020General/RuleSecond.lean -/
section FileRuleSecond
/-! Recover the two disjoint forms and their pairwise products from the field moments. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def baseKind : Fin 2 → Tag := ![.g,.w]

namespace Book
variable (v : Book n m r)

def baseField (i j : Fin 2) :=
  let tag := baseKind j
  if i = 0 then
    (lowWeight (m+1) r * (v.field tag .U [] - v.offset*v.raw tag []) -
       lowWeight m r * v.field tag .J []) / upWeight m r
  else v.field tag .J []

def again :=
  (lowWeight (m+1) r * v.square .p .U .J - lowWeight m r * v.square .p .J .J)/upWeight m r

def twice :=
  (lowWeight (m+1) r ^ 2 * (v.square .p .U .U - v.offset^2) -
    2*upWeight m r*lowWeight m r*v.again - lowWeight m r ^ 2 * v.square .p .J .J) /
    upWeight m r ^ 2

def baseSquare : Array2 2 :=
  ![![v.twice,v.again],![v.again,v.square .p .J .J]]

def baseW (i j : Fin 2) := v.baseField i j - v.baseL i j
def baseZ (i j : Fin 2) := v.baseSquare i j - v.baseL i j

end Book

theorem row_active (u : Setup n m r) (j : Fin 2) :
    u.row (baseKind j) [] = active r u.G u.H j := by
  fin_cases j
  · exact (row_one u).2.1
  exact (row_one u).2.2.1

theorem Admissible.baseField (h : Admissible u z) (i j : Fin 2) :
    u.book.baseField i j = ip r (D r (active r u.G u.H i)) (active r u.G u.H j) := by
  simp only [Book.baseField,row_field,row_mean,row_active,Charge.value,h.read_offset]
  fin_cases i
  · exact (h.frame.field_upper u.G u.H (active r u.G u.H j)).symm
  rw [second_eq h.frame.within.le]
  rfl

theorem field_pair (u : Setup n m r) (a b : Charge) :
    u.book.square .p a b = ip r (a.value m r u.G u.H) (b.value m r u.G u.H) := by
  rw [read_square]
  simp only [Tag.value,one_mul]
  exact JointAvg.upper _ _

theorem Admissible.again (h : Admissible u z) : u.book.again =
    ip r (D r (ind u.G)) (secondField r u.H) := by
  simp only [Book.again,field_pair,Charge.value]
  exact (h.frame.field_mixed _ _).symm

theorem Admissible.twice (h : Admissible u z) : u.book.twice =
    ip r (D r (ind u.G)) (D r (ind u.G)) := by
  simp only [Book.twice,field_pair,Charge.value,h.again,h.read_offset]
  exact (h.frame.field_square _ _).symm

theorem Admissible.baseSquare (h : Admissible u z) :
    u.book.baseSquare = fun i j =>
      ip r (D r (active r u.G u.H i)) (D r (active r u.G u.H j)) := by
  simp only [Book.baseSquare,h.again,h.twice,field_pair,Charge.value,second_eq h.frame.within.le]
  -- Give the symmetric entry explicitly for the Lean 4.36 elaborator.
  funext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact comm (space r (Fin n)) (D r (ind u.G)) (D r (nested (r-1) u.H))
  · rfl

theorem Admissible.baseW (h : Admissible u z) :
    u.book.baseW = W r (active r u.G u.H) := by
  ext i j
  rw [Book.baseW,h.baseField,h.baseL,W]

theorem Admissible.baseZ (h : Admissible u z) :
    u.book.baseZ = Z r (active r u.G u.H) := by
  ext i j
  rw [Book.baseZ,h.baseSquare,h.baseL,Z]

theorem Admissible.baseBand (h : Admissible u z) :
    MatrixBand (lo r (n-r)) (hi r (n-r)) u.book.baseR u.book.baseW u.book.baseZ := by
  rw [h.baseR,h.baseW,h.baseZ]
  exact h.frame.base_band h.line.toPair

end Erdos1020.Slice.Traces.Moments
end
end FileRuleSecond

/- Erdos1020General/RuleSpectrum.lean -/
section FileRuleSpectrum
/-! Flatten the second-degree spectral constraint and the four-by-four mixed form. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ} {a b : ℝ}

def squareForm (a b : ℝ) (P Q R : Array2 d) : Array2 d :=
  fun i j => (b-a)*Q i j + a*b*P i j - R i j

theorem form_scaled (x : Fin d → ℝ) (A : Array2 d) (c : ℝ) :
    form x x (fun i j => c*A i j) = c*form x x A := by
  simp only [form,mul_left_comm (x _) c _,← mul_sum]

theorem squareForm_pos {P Q R : Array2 d} (h : MatrixBand a b P Q R) :
    Positive (squareForm a b P Q R) := by
  unfold squareForm
  rw [Positive.sub_iff]
  intro x
  rw [form_affine x (fun i j => (b-a)*Q i j) P (a*b),form_scaled]
  exact (h.1 x).2.2

def mixedForm (P Q R : Array2 2) : Array2 4 :=
  ![![P 0 0,P 0 1,Q 0 0,Q 1 0],
    ![P 1 0,P 1 1,Q 0 1,Q 1 1],
    ![Q 0 0,Q 0 1,R 0 0,R 0 1],
    ![Q 1 0,Q 1 1,R 1 0,R 1 1]]

theorem mixedForm_pos {P Q R : Array2 2} (h : MatrixBand a b P Q R) :
    Positive (mixedForm P Q R) := by
  intro x
  let v : Fin 2 → ℝ := ![x 0,x 1]
  let w : Fin 2 → ℝ := ![x 2,x 3]
  have e : form x x (mixedForm P Q R) = form v v P + 2 * form w v Q + form w w R := by
    simp [v,w,form,mixedForm,Fin.sum_univ_succ]
    ring
  rw [e]
  exact h.2 v w

def Book.baseTests (v : Book n m r) : List Sheet :=
  ⟨2,v.baseL⟩ :: spectrum n r v.baseR v.baseW ++
    [⟨2,squareForm (lo r (n-r)) (hi r (n-r)) v.baseR v.baseW v.baseZ⟩,
     ⟨4,mixedForm v.baseR v.baseW v.baseZ⟩]

theorem Admissible.baseTests (h : Admissible u z) : ∀ a ∈ u.book.baseTests, a.holds := by
  have l : Positive u.book.baseL := by rw [h.baseL]; exact first_gram _ _
  have s := squareForm_pos h.baseBand
  have m' := mixedForm_pos h.baseBand
  simp only [Book.baseTests,spectrum,List.cons_append,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies]
  exact ⟨l,h.baseBand.two.1,h.baseBand.two.2,s,m',fun _ => trivial⟩

def baseRows (n m r : ℕ) (_z : Region) (v : Book n m r) : List ℝ :=
  v.baseScalars ++ [v.cliqueScalar] ++ package v.baseTests

theorem sizes_base (n m r : ℕ) (z : Region) (v : Book n m r) :
    (baseRows n m r z v).length = 26 := by
  rw [baseRows,List.length_append,package_size]
  change 4 + Certificate.extent [2,2,2,2,4] = 26
  decide +kernel

end Erdos1020.Slice.Traces.Moments
end
end FileRuleSpectrum

/- Erdos1020General/RulePowers.lean -/
section FileRulePowers
/-! Population powers, including both normalizations of the interval matrices. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ}

def Book.ceiling (v : Book n m r) :=
  inflation n r * (1-v.mu) / lowWeight (m+1) r

def Book.ceilingSharp (v : Book n m r) :=
  v.ceiling - inflation n r * lowWeight m r * (1/(r:ℝ)) * (1-v.h) * siteScale n r /
    lowWeight (m+1) r

def Book.bottom (v : Book n m r) :=
  -(inflation n r * (v.mu-(upWeight m r+lowWeight m r*(1/(r:ℝ)))*v.h*siteScale n r) /
    lowWeight (m+1) r)

theorem Admissible.ceilingSharp (h : Admissible u z) :
    u.book.ceilingSharp = pointCap m r u.G u.H := by
  rw [Book.ceilingSharp,Book.ceiling,h.read_mu,h.read_h,pointCap]

theorem Admissible.pointBounds (h : Admissible u z) (i : Fin n) :
    u.book.bottom ≤ u.c i ∧ u.c i ≤ u.book.ceilingSharp ∧
      u.book.ceilingSharp ≤ u.book.ceiling := by
  have hr := h.frame.hr
  have hm := h.frame.hm
  have p := h.line.toPair.point_caps hm (by omega) h.frame.ground i
  rw [Book.bottom,Book.ceilingSharp,Book.ceiling,h.read_mu,h.read_h]
  refine ⟨p.1,p.2,sub_le_self _ ?_⟩
  have f := inflation_pos (by omega : 1 ≤ r) h.frame.within
  have b := low_pos hm (by omega : 2 ≤ r)
  have w := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have q : 0 ≤ 1 - mean (r-1) u.H :=
    sub_nonneg.mpr (avg_range fun Y _ => h.line.range Y).2
  have a : 0 ≤ siteScale n r := div_nonneg (Nat.cast_nonneg _) (extensions_pos h.frame.within.le).le
  positivity

def labelSheet (P : ℕ → ℝ) (f : Fin d → ℕ) : Sheet :=
  ⟨d,fun i j => P (f i+f j)⟩

def intervalSheet (P : ℕ → ℝ) (a b : ℝ) (f : Fin d → ℕ) : Sheet :=
  ⟨d,fun i j => (b+a)*P (f i+f j+1) - P (f i+f j+2) - b*a*P (f i+f j)⟩

def minorSheet (P : ℕ → ℝ) (f : Fin d → ℕ) : Sheet :=
  ⟨d,fun i j => P 2*P (f i+f j) - P (f i+1)*P (f j+1)⟩

def Sheet.times (a : Sheet) (x : ℝ) : Sheet := ⟨a.dim,fun i j => x*a.cell i j⟩

theorem Sheet.holds.times {a : Sheet} (h : a.holds) {x : ℝ} (hx : 0 ≤ x) :
    (a.times x).holds := Positive.smul h hx

theorem Admissible.powers (h : Admissible u z) (f : Fin d → ℕ) :
    (labelSheet u.book.S f).holds ∧
    (intervalSheet u.book.S u.book.bottom u.book.ceiling f).holds ∧
    (minorSheet u.book.S f).holds := by
  have p := h.frame.kap_pos.le
  exact ⟨pow_gram p univ u.c f,pow_interval (S := univ) (c := u.c) p
    (fun i _ => (h.pointBounds i).1)
    (fun i _ => (h.pointBounds i).2.1.trans (h.pointBounds i).2.2) f,
    pow_cov _ univ u.c f⟩

def Book.powerTests (v : Book n m r) : List Sheet :=
  [labelSheet v.S ![1,2,3,4],intervalSheet v.S v.bottom v.ceiling ![1,2,3],
   (labelSheet v.S ![0,1,2,3]).times (1/(r:ℝ)),
   (intervalSheet v.S v.bottom v.ceiling ![0,1,2]).times (1/(r:ℝ)),
   minorSheet v.S ![2,3]]

theorem Admissible.powerTests (h : Admissible u z) : ∀ a ∈ u.book.powerTests, a.holds := by
  have e : 0 ≤ 1/(r:ℝ) := by positivity
  simp only [Book.powerTests,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨(h.powers ![1,2,3,4]).1,(h.powers ![1,2,3]).2.1,
    (h.powers ![0,1,2,3]).1.times e,(h.powers ![0,1,2]).2.1.times e,
    (h.powers ![2,3]).2.2,fun _ => trivial⟩

end Erdos1020.Slice.Traces.Moments
end
end FileRulePowers

/- Erdos1020General/RuleRange.lean -/
section FileRuleRange
/-! The scalar products and the six matrices from the two parameter intervals. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def vLo (k r : ℕ) (z : Region) : ℝ :=
  let v := (coordinates k r (∅ : Family (k*r-1)) (fun _ => 0)).vStar
  match z with
  | .low => floorV k r
  | .high => 11/10*v
  | .small | .medium | .large => 17/20*v
  | _ => 1/1000

theorem Admissible.bounds (h : Admissible u z) :
    eLo (m+1) r z ≤ u.book.e ∧ u.book.e ≤ eHi (m+1) r z ∧
    vLo (m+1) r z ≤ u.book.energy ∧ u.book.energy ≤ vHi (m+1) r z := by
  obtain ⟨a,b,c⟩ := box_endpoints h.region
  refine ⟨a,b,?_,c⟩
  have t := h.region
  cases z <;> simp only [InRegion,Near] at t
  · exact t.2.2.1
  · exact t.2.2.1
  · exact t.2.2.1
  · exact t.2.2.1
  · exact t.1.2.2.1
  · exact t.1.2.2.1
  · exact t.1.2.2.1

def outerSheet {d : ℕ} (a : Fin d → ℝ) : Sheet := ⟨d,fun i j => a i * a j⟩

theorem outerSheet_pos {d : ℕ} (a : Fin d → ℝ) : (outerSheet a).holds := Positive.outer a

def brackets {d : ℕ} (f : Fin d → ℝ) (a x b : ℝ) :=
  [(outerSheet f).times (x-a),(outerSheet f).times (b-x),(outerSheet f).times ((b-x)*(x-a))]

theorem brackets_pos {d : ℕ} (f : Fin d → ℝ) {a b x : ℝ} (l : a ≤ x) (t : x ≤ b) :
    ∀ A ∈ brackets f a x b, A.holds := by
  have p := outerSheet_pos f
  simp only [brackets,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨p.times (sub_nonneg.mpr l),p.times (sub_nonneg.mpr t),
    p.times (mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr l)),fun _ => trivial⟩

def Book.scalars (v : Book n m r) : Fin 12 → ℝ :=
  ![1,v.e,v.energy,v.S 3,v.S 4,v.e^2,v.e*v.energy,v.energy^2,
    v.raw .h [1],v.raw .h [1,1],v.raw .h [2],v.raw .t [1,1]]

def Book.boxTests (v : Book n m r) (z : Region) :=
  let f := ![1,v.e,v.energy]
  [outerSheet v.scalars] ++ brackets f (eLo (m+1) r z) v.e (eHi (m+1) r z) ++
    brackets f (vLo (m+1) r z) v.energy (vHi (m+1) r z)

theorem Admissible.boxTests (h : Admissible u z) : ∀ a ∈ u.book.boxTests z, a.holds := by
  obtain ⟨a,b,c,d⟩ := h.bounds
  simp only [Book.boxTests,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨⟨outerSheet_pos _,brackets_pos _ a b⟩,brackets_pos _ c d⟩

def rangeRows (n m r : ℕ) (z : Region) (v : Book n m r) :=
  package (v.powerTests ++ v.boxTests z)

theorem sizes_range (n m r : ℕ) (z : Region) (v : Book n m r) :
    (rangeRows n m r z v).length = 149 := by
  rw [rangeRows,package_size]
  change Certificate.extent [4,3,4,3,2,12,3,3,3,3,3,3] = 149
  decide +kernel

end Erdos1020.Slice.Traces.Moments
end
end FileRuleRange

/- Erdos1020General/RulePanel.lean -/
section FileRulePanel
/-! Collect scalar signs before lower triangles, in the order used by the sign test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

open Certificate

structure Panel where
  scalars : List ℝ
  blocks : List Sheet

def Panel.fits (p : Panel) (k : ℕ) (ds : List ℕ) :=
  p.scalars.length = k ∧ p.blocks.map Sheet.dim = ds

def Panel.holds (p : Panel) :=
  (∀ a ∈ p.scalars, 0 ≤ a) ∧ (∀ t ∈ p.blocks, t.holds)

def Panel.add (p q : Panel) : Panel := ⟨p.scalars ++ q.scalars,p.blocks ++ q.blocks⟩

def blank : Panel := ⟨[],[]⟩

variable {p q : Panel} {k d : ℕ} {ds es : List ℕ}

theorem Panel.fits.add (a : p.fits k ds) (b : q.fits d es) :
    (p.add q).fits (k+d) (ds++es) := by
  simp only [Panel.fits,Panel.add,List.length_append,List.map_append,a.1,a.2,b.1,b.2,and_self]

theorem Panel.holds.add (a : p.holds) (b : q.holds) : (p.add q).holds := by
  simp only [Panel.holds,Panel.add,List.forall_mem_append]
  exact ⟨⟨a.1,b.1⟩,a.2,b.2⟩

theorem blank_holds : blank.holds := by simp [blank,Panel.holds]

def Panel.rows (p : Panel) (eqs : List ℝ) := eqs ++ p.scalars ++ package p.blocks

theorem Panel.length (a : p.fits k ds) (eqs : List ℝ) :
    (p.rows eqs).length = eqs.length + k + Certificate.extent ds := by
  rw [rows,List.length_append,List.length_append,a.1,package_size,a.2]

theorem extent_ones (k : ℕ) : Certificate.extent (List.replicate k 1) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,Certificate.extent,ih,show Certificate.tri 1 = 1 by decide,add_comm]

theorem Panel.feasible (a : p.fits k ds) (b : p.holds)
    {eqs : List ℝ} (l : eqs.length = 6) (e : ∀ x ∈ eqs, x = 0)
    {v : Fin d → ℝ} (align : Align (readAt v) 0 (p.rows eqs)) :
    Feasible 6 (List.replicate k 1 ++ ds) v := by
  rw [Panel.rows] at align
  obtain ⟨pre,blocks⟩ := align.split
  obtain ⟨first,singles⟩ := pre.split
  simp only [List.length_append,l,a.1,zero_add] at first singles blocks
  rw [Feasible,valid_append,extent_ones,scalar_valid]
  refine ⟨?_,?_,a.2 ▸ valid_pack b.2 blocks⟩
  · intro i
    have t : i.val < eqs.length := by rw [l]; exact i.isLt
    have y := first i.val _ (List.getElem?_eq_getElem t)
    simpa only [zero_add,e _ (List.getElem_mem _)] using y
  intro i hi
  have t : i < p.scalars.length := by rw [a.1]; exact hi
  rw [singles _ _ (List.getElem?_eq_getElem t)]
  exact b.1 _ (List.getElem_mem _)

def Book.core (v : Book n m r) (z : Region) : Panel :=
  ⟨v.baseScalars ++ v.caps ++ v.boundaryScalars z ++ [v.cliqueScalar],
   v.baseTests ++ v.jointTests ++ v.stateTests ++ v.border z ++ v.powerTests ++ v.boxTests z⟩

theorem coreFits (v : Book n m r) (z : Region) : (v.core z).fits 10 common := ⟨rfl,rfl⟩

theorem Admissible.core (h : Admissible u z) : (u.book.core z).holds := by
  simp only [Panel.holds,Book.core,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨⟨⟨⟨h.baseScalars,h.capTests⟩,h.boundary_scalars⟩,h.estimates.2⟩,
    ⟨⟨⟨⟨h.baseTests,h.jointTests⟩,h.stateTests⟩,h.border⟩,h.powerTests⟩,h.boxTests⟩

def coreRows (n m r : ℕ) (z : Region) (v : Book n m r) :=
  (v.splice.core z).rows v.splice.equalities

theorem eqs_length (v : Book n m r) : v.equalities.length = 6 := by
  rw [Book.equalities,List.length_ofFn]

theorem coreCount (n m r : ℕ) (z : Region) (v : Book n m r) :
    (coreRows n m r z v).length = 2062 := by
  rw [coreRows,Panel.length (coreFits _ _),eqs_length]
  decide +kernel

theorem Admissible.core_valid (h : Admissible u z) {w : Fin d → ℝ}
    (align : Align (readAt w) 0 (coreRows n m r z u.book)) :
    Feasible 6 (List.replicate 10 1 ++ common) w := by
  rw [coreRows,h.splice] at align
  exact Panel.feasible (coreFits _ _) h.core (eqs_length _) h.equalities align

end Erdos1020.Slice.Traces.Moments
end
end FileRulePanel

/- Erdos1020General/RuleMargins.lean -/
section FileRuleMargins
/-! Explicit indices of the extra sign pairs in the two wide column orders. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

open Certificate

def priority (a : Bool) : List ℕ :=
  [3,4,11,12,13,24,25,26,45,46] ++
    if a then 172 :: List.range' 180 54 else List.range' 52 55

theorem priority_size (a : Bool) : (priority a).length = 65 := by
  cases a <;> decide +kernel

theorem priority_valid (z : Region) : ∀ i ∈ priority (marked z), i < width z := by
  unfold width
  cases marked z <;> decide +kernel

def Book.column (v : Book n m r) (z : Region) (i : ℕ) :=
  ((rowAt (order (m+1) z) i).map v.get).prod

def Book.signPair (v : Book n m r) (z : Region) (i : ℕ) :=
  let q := feeAt (fees (m+1) r z) i
  [q - v.column z i,q + v.column z i]

def Book.extra (v : Book n m r) (z : Region) :=
  (priority (marked z)).flatMap (v.signPair z)

def Book.margins (v : Book n m r) (z : Region) : Panel :=
  if m+1 ≤ 4 then blank else ⟨v.extra z,[]⟩

theorem pairs_size (v : Book n m r) (z : Region) (l : List ℕ) :
    (l.flatMap (v.signPair z)).length = 2*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 2 + 2*l.length = 2*(l.length+1)
    omega

theorem margins_fit (v : Book n m r) (z : Region) :
    (v.margins z).fits (if m+1 ≤ 4 then 0 else 130) [] := by
  rw [Book.margins]
  split
  · exact ⟨rfl,rfl⟩
  refine ⟨?_,rfl⟩
  change (v.extra z).length = 130
  rw [Book.extra,pairs_size,priority_size]

theorem Admissible.signPair (h : Admissible u z) (i : ℕ) (hi : i < width z) :
    ∀ x ∈ u.book.signPair z i, 0 ≤ x := by
  have a : |u.book.column z i| ≤ feeAt (fees (m+1) r z) i :=
    absolute h.toMeets ⟨i,hi⟩
  obtain ⟨d,e⟩ := abs_le.mp a
  simp only [Book.signPair,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨sub_nonneg.mpr e,by linarith only [d],fun _ => trivial⟩

theorem Admissible.margins (h : Admissible u z) : (u.book.margins z).holds := by
  rw [Book.margins]
  split
  · exact blank_holds
  refine ⟨?_,by simp⟩
  intro x hx
  obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp hx
  exact h.signPair i (priority_valid _ i hi) x e

def unmarkedRows (n m r : ℕ) (z : Region) (v : Book n m r) :=
  ((v.splice.core z).add (v.margins z)).rows v.splice.equalities

theorem Admissible.unmarked (h : Admissible u z) (hz : marked z = false)
    {w : Fin (height (m+1) z) → ℝ}
    (align : Align (readAt w) 0 (unmarkedRows n m r z u.book)) :
    Feasible 6 (shapes (m+1) z) w := by
  rw [unmarkedRows,h.splice] at align
  have e := Panel.feasible ((coreFits u.book z).add (margins_fit u.book z))
    (h.core.add h.margins) (eqs_length _) h.equalities align
  simpa only [shapes,singles,hz,Bool.false_eq_true,↓reduceIte] using e

def ArraysAligned (m r : ℕ) (z : Region) (a : ArrayAt m z) :=
  ∀ u : Setup ((m+1)*r-1) m r, Admissible u z →
    Align (readAt (scores a (assignment u z))) 0 (unmarkedRows _ m r z u.book)

theorem unmarked_laws {a : ArrayAt m z} (hz : marked z = false)
    (h : ArraysAligned m r z a) : RowLaws m r z a :=
  fun u hu => hu.unmarked hz (h u hu)

end Erdos1020.Slice.Traces.Moments
end
end FileRuleMargins

/- Erdos1020General/RuleMarks.lean -/
section FileRuleMarks
/-! Mark means and the variance decomposition, including both ends of the cut. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def sep := v.get .sep
def cut := v.get .z
def tail (j : ℕ) := v.S j - v.mark j
def meanTail := -Traces.ratio m r * v.q
def vm := v.mark 2 - markScale n m r * v.q^2
def va := v.tail 2 - markScale n m r * Traces.ratio m r * v.q^2
def quad (b : ℝ) := (b+v.sep)*v.q-b*v.sep-v.mark 2/markScale n m r

end Book

def bottomMark (n m r : ℕ) (z : Region) := -Traces.ratio m r * topCap n m r z

theorem read_mark (u : Setup n m r) (j : ℕ) :
    u.book.mark j = powMass (kap n r) u.M u.c j := rfl

theorem Admissible.read_tail (h : Admissible u z) (j : ℕ) :
    u.book.tail j = powMass (kap n r) u.T u.c j := by
  rw [Book.tail,read_S,read_mark,pow_join h.frame,add_sub_cancel_left]

theorem Admissible.scale_pos (h : Admissible u z) : 0 < markScale n m r := by
  have hm := h.frame.hm
  exact mul_pos h.frame.kap_pos (by positivity)

theorem Admissible.read_q (h : Admissible u z) : u.book.q = avg u.M u.c := by
  rw [Book.q,read_mark,mass_one,h.frame.size,mul_comm (m:ℝ)]
  exact mul_div_cancel_left₀ _ h.scale_pos.ne'

theorem zero_sum (u : Setup n m r) : ∑ i, u.c i = 0 := label_zero _ _ _ _

theorem Admissible.meanTail (h : Admissible u z) : u.book.meanTail = avg u.T u.c := by
  rw [Book.meanTail,h.read_q,h.frame.mean_balance (zero_sum u)]

theorem Admissible.vm (h : Admissible u z) :
    u.book.vm = spread (kap n r) u.M u.c := by
  rw [Book.vm,h.read_q,read_mark,h.frame.mark_two]

theorem Admissible.va (h : Admissible u z) :
    u.book.va = spread (kap n r) u.T u.c := by
  rw [Book.va,h.read_q,h.read_tail,h.frame.other_two (zero_sum u)]

theorem Admissible.split (h : Admissible u z) :
    0 ≤ u.book.vm ∧ 0 ≤ u.book.va ∧
    u.book.vm + u.book.va + markScale n m r*(1+Traces.ratio m r)*u.book.q^2 = u.book.energy := by
  rw [h.vm,h.va,h.read_q,read_energy]
  exact ⟨spread_nn h.frame.kap_pos.le _ _,spread_nn h.frame.kap_pos.le _ _,
    h.frame.total_two (zero_sum u)⟩

theorem Admissible.separates (h : Admissible u z) :
    Separates u.M u.T u.c u.book.sep ∧ Separates u.M u.T u.c u.book.cut := by
  have ord : Antitone u.c := h.frame.ordered h.line.toPair
  exact ⟨h.frame.at_last ord h.last,h.frame.at_first ord h.next⟩

theorem Admissible.upperCap (h : Admissible u z) :
    u.book.ceilingSharp ≤ topCap n m r z := by
  obtain ⟨l,g,_⟩ := box_endpoints h.region
  rw [h.ceilingSharp]
  exact (h.frame.region_caps h.line l g u.last).2.2

theorem Admissible.ordering (h : Admissible u z) :
    0 ≤ u.book.q ∧ bottomMark n m r z ≤ u.book.meanTail ∧
    u.book.meanTail ≤ u.book.cut ∧ u.book.cut ≤ u.book.sep ∧
    u.book.sep ≤ u.book.q ∧ u.book.q ≤ u.book.ceilingSharp := by
  have a := h.frame.cut_bounds (zero_sum u) h.separates.1
    (fun i _ => (h.pointBounds i).2.1)
  have b := h.frame.cut_bounds (zero_sum u) h.separates.2
    (fun i _ => (h.caps i).2)
  rw [Book.meanTail,h.read_q]
  exact ⟨a.1,b.2.1,b.2.2.1,h.separates.2.1 u.last h.last.mem,a.2.2.2.1,a.2.2.2.2⟩

theorem Admissible.mark_bounds (h : Admissible u z) (i : Fin n) (hi : i ∈ u.M) :
    bottomMark n m r z ≤ u.c i ∧ u.c i ≤ u.book.ceilingSharp := by
  obtain ⟨_,a,b,c,_,_⟩ := h.ordering
  exact ⟨a.trans (b.trans (c.trans (h.separates.1.1 i hi))),(h.pointBounds i).2.1⟩

theorem Admissible.quad (h : Admissible u z) {b : ℝ} (hb : u.book.ceilingSharp ≤ b) :
    0 ≤ u.book.quad b := by
  rw [Book.quad,h.read_q,read_mark]
  exact sub_nonneg.mpr (h.frame.top_two h.separates.1.1
    (fun i _ => (h.pointBounds i).2.1.trans hb)).1

theorem Admissible.mean_bound (h : Admissible u z) :
    u.book.vm / markScale n m r ≤
      (topCap n m r z-u.book.q)*(u.book.q-bottomMark n m r z) := by
  rw [h.vm,h.read_q]
  exact (h.frame.top_two (c := u.c) (fun i hi => (h.mark_bounds i hi).1)
    (fun i _ => (h.caps i).2)).2

end Erdos1020.Slice.Traces.Moments
end
end FileRuleMarks

/- Erdos1020General/RuleMarkForms.lean -/
section FileRuleMarkForms
/-! Power and endpoint matrices in each population and a joint matrix with a mark indicator. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ}

def upperSheet (P : ℕ → ℝ) (b : ℝ) (f : Fin d → ℕ) : Sheet :=
  ⟨d,fun i j => b*P (f i+f j) - P (f i+f j+1)⟩

def lowerSheet (P : ℕ → ℝ) (a : ℝ) (f : Fin d → ℕ) : Sheet :=
  ⟨d,fun i j => P (f i+f j+1) - a*P (f i+f j)⟩

def Book.indicator (v : Book n m r) : Sheet :=
  let f : Fin 3 → ℕ := ![1,2,1]
  let test : Fin 3 → Bool := ![false,false,true]
  ⟨3,fun i j => (if test i || test j then v.mark else v.S) (f i+f j)⟩

theorem Admissible.indicator (h : Admissible u z) : u.book.indicator.holds := by
  have t := condition_gram h.frame.kap_pos.le u.M u.c ![1,2,1] ![false,false,true]
  refine Eq.mp (congrArg Positive ?_) t
  ext i j
  change _ = (if (![false,false,true] : Fin 3 → Bool) i || ![false,false,true] j then
    u.book.mark else u.book.S) (![1,2,1] i + ![1,2,1] j)
  split <;> rfl

theorem Admissible.markForms (h : Admissible u z) (f : Fin d → ℕ) :
    (labelSheet u.book.mark f).holds ∧
    (intervalSheet u.book.mark (bottomMark n m r z) (topCap n m r z) f).holds ∧
    (intervalSheet u.book.mark (bottomMark n m r z) u.book.ceilingSharp f).holds ∧
    (upperSheet u.book.mark (topCap n m r z) f).holds ∧
    (lowerSheet u.book.mark (bottomMark n m r z) f).holds := by
  have p := h.frame.kap_pos.le
  have a : ∀ i ∈ u.M, bottomMark n m r z ≤ u.c i := fun i hi => (h.mark_bounds i hi).1
  have b : ∀ i ∈ u.M, u.c i ≤ topCap n m r z := fun i _ => (h.caps i).2
  exact ⟨pow_gram p u.M u.c f,pow_interval p a b f,
    pow_interval p a (fun i hi => (h.mark_bounds i hi).2) f,pow_endpoints p a b f⟩

theorem Admissible.tailForms (h : Admissible u z) (f : Fin d → ℕ) :
    (labelSheet u.book.tail f).holds ∧
    (intervalSheet u.book.tail (-baseCap n m r z) (topCap n m r z) f).holds ∧
    (upperSheet u.book.tail (topCap n m r z) f).holds ∧
    (lowerSheet u.book.tail (-baseCap n m r z) f).holds := by
  have p := h.frame.kap_pos.le
  have a : ∀ i ∈ u.T, -baseCap n m r z ≤ u.c i := fun i _ => (h.caps i).1
  have b : ∀ i ∈ u.T, u.c i ≤ topCap n m r z := fun i _ => (h.caps i).2
  rw [show u.book.tail = powMass (kap n r) u.T u.c from funext h.read_tail]
  exact ⟨pow_gram p u.T u.c f,pow_interval p a b f,pow_endpoints p a b f⟩

def Book.markTests (v : Book n m r) (z : Region) : List Sheet :=
  let top := topCap n m r z
  let lower := bottomMark n m r z
  let base := -baseCap n m r z
  [labelSheet v.mark ![0,1,2,3],intervalSheet v.mark lower top ![0,1,2],
   upperSheet v.mark top ![0,1,2],lowerSheet v.mark lower ![0,1,2],
   labelSheet v.tail ![1,2,3],intervalSheet v.tail base top ![1,2],
   upperSheet v.tail top ![1,2],lowerSheet v.tail base ![1,2],
   (labelSheet v.tail ![0,1,2,3]).times (1/(r:ℝ)),
   (intervalSheet v.tail base top ![0,1,2]).times (1/(r:ℝ)),
   intervalSheet v.mark lower v.ceilingSharp ![0,1,2],v.indicator]

theorem Admissible.markTests (h : Admissible u z) : ∀ a ∈ u.book.markTests z, a.holds := by
  have e : 0 ≤ 1/(r:ℝ) := by positivity
  obtain ⟨_,a,b,c,d⟩ := h.markForms ![0,1,2]
  obtain ⟨_,s,t,v⟩ := h.tailForms ![1,2]
  simp only [Book.markTests,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨(h.markForms ![0,1,2,3]).1,a,c,d,(h.tailForms ![1,2,3]).1,s,t,v,
    (h.tailForms ![0,1,2,3]).1.times e,(h.tailForms ![0,1,2]).2.1.times e,b,h.indicator,
    fun _ => trivial⟩

end Erdos1020.Slice.Traces.Moments
end
end FileRuleMarkForms

/- Erdos1020General/RuleMarkRange.lean -/
section FileRuleMarkRange
/-! Interval and quadratic signs for the mark mean and the two separating coefficients. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.cutChecks (v : Book n m r) (z : Region) (w : ℝ) :=
  [w-v.meanTail,v.ceilingSharp-w,(w-bottomMark n m r z)*(topCap n m r z-w)]

def Book.markScalars (v : Book n m r) (z : Region) :=
  [v.q,v.q-v.sep,v.sep-v.cut] ++
  v.cutChecks z v.q ++ v.cutChecks z v.sep ++ v.cutChecks z v.cut ++
  [v.vm,v.va,v.quad v.ceilingSharp,v.quad (topCap n m r z),
    (topCap n m r z-v.q)*(v.q-bottomMark n m r z)-v.vm/markScale n m r]

theorem Admissible.cutChecks (h : Admissible u z) {w : ℝ}
    (l : u.book.meanTail ≤ w) (t : w ≤ u.book.q) :
    ∀ x ∈ u.book.cutChecks z w, 0 ≤ x := by
  obtain ⟨_,a,_,_,_,b⟩ := h.ordering
  simp only [Book.cutChecks,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨sub_nonneg.mpr l,sub_nonneg.mpr (t.trans b),
    mul_nonneg (sub_nonneg.mpr (a.trans l)) (sub_nonneg.mpr ((t.trans b).trans h.upperCap)),
    fun _ => trivial⟩

theorem Admissible.markScalars (h : Admissible u z) : ∀ x ∈ u.book.markScalars z, 0 ≤ x := by
  obtain ⟨v,_,a,b,c,_⟩ := h.ordering
  simp only [Book.markScalars,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies]
  exact ⟨⟨⟨⟨⟨v,sub_nonneg.mpr c,sub_nonneg.mpr b,fun _ => trivial⟩,
    h.cutChecks ((a.trans b).trans c) le_rfl⟩,h.cutChecks (a.trans b) c⟩,
    h.cutChecks a (b.trans c)⟩,h.split.1,h.split.2.1,h.quad le_rfl,h.quad h.upperCap,
    sub_nonneg.mpr h.mean_bound,fun _ => trivial⟩

def Book.markPanel (v : Book n m r) (z : Region) : Panel := ⟨v.markScalars z,v.markTests z⟩

theorem Admissible.markPanel (h : Admissible u z) : (u.book.markPanel z).holds :=
  ⟨h.markScalars,h.markTests⟩

def markRows (n m r : ℕ) (z : Region) (v : Book n m r) :=
  (v.markPanel z).rows []

theorem markFits (v : Book n m r) (z : Region) :
    (v.markPanel z).fits 17 [4,3,3,3,3,2,2,2,4,3,3,3] := ⟨rfl,rfl⟩

theorem markCount (n m r : ℕ) (z : Region) (v : Book n m r) :
    (markRows n m r z v).length = 88 := by
  rw [markRows,Panel.length (markFits _ _)]
  decide +kernel

end Erdos1020.Slice.Traces.Moments
end
end FileRuleMarkRange

/- Erdos1020General/RuleWeights.lean -/
section FileRuleWeights
/-! The six exterior rates, their ordering, and the two weighted masses. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def z0 := v.get .z0
def z1 := v.get .z1
def t0 := v.get .t0
def t1 := v.get .t1
def p0 := v.get .p0
def p1 := v.get .p1
def pi := Score m (r-1) v.z0 v.z1
def gain := (1-lowerFail (m+1) r)*v.z0 + lowerFail (m+1) r*v.z1
def cost0 := (1-lowerFail (m+1) r)*v.z0 - upWeight (m+1) r*(v.e-eMin (m+1) r)
def cost1 := lowerFail (m+1) r*v.z1 + upWeight (m+1) r*(v.e-eMin (m+1) r)

end Book

theorem Admissible.read_pi (h : Admissible u z) :
    u.book.pi = exteriorAverage (m+1) r u.G u.H := by
  change Score m (r-1) (avg (layer r u.T) (ind u.G)) (avg (layer (r-1) u.T) u.H) = _
  rw [h.exterior]
  rfl

theorem Admissible.read_gain (h : Admissible u z) :
    u.book.gain = mass m r u.G u.H u.T := by
  rw [← h.frame.spent]
  change u.book.gain = u.book.cost0 + u.book.cost1
  unfold Book.gain Book.cost0 Book.cost1
  ring

theorem Admissible.rates (h : Admissible u z) :
    (0 ≤ u.book.z0 ∧ u.book.z0 ≤ 1) ∧ (0 ≤ u.book.z1 ∧ u.book.z1 ≤ 1) ∧
    (0 ≤ u.book.t0 ∧ u.book.t0 ≤ 1) ∧ (0 ≤ u.book.t1 ∧ u.book.t1 ≤ 1) ∧
    (0 ≤ u.book.p0 ∧ u.book.p0 ≤ 1) ∧ (0 ≤ u.book.p1 ∧ u.book.p1 ≤ 1) := by
  have g := ind_range u.G
  have b := h.line.range
  exact ⟨avg_range (S := layer r u.T) fun i _ => g i,
    avg_range (S := layer (r-1) u.T) fun i _ => b i,
    single_range g r u.M u.T,single_range b (r-1) u.M u.T,
    last_range g r u.last u.T,last_range b (r-1) u.last u.T⟩

theorem Admissible.coupled (h : Admissible u z) :
    u.book.z1 ≤ u.book.z0 ∧ u.book.t0 ≤ u.book.t1 ∧ u.book.p0 ≤ u.book.p1 ∧
    u.book.p0 ≤ 1-u.book.z0 ∧ u.book.p1 ≤ 1-u.book.z1 := by
  have p := h.frame
  have ht := p.room
  have hr := p.hr
  have a := p.order.disjoint
  have e := h.line.toPair
  exact ⟨increase e (by omega : 1 ≤ r) (by omega : r ≤ u.T.card),
    single_increase e (by omega : 2 ≤ r) (by omega) a,
    last_increase e (by omega : 2 ≤ r) (by omega) (disjoint_left.mp a h.last.mem),
    last_ceiling (decreasing_ind e.shifted) p.order h.last.mem (by omega : 1 ≤ r) (by omega),
    last_ceiling e.dec p.order h.last.mem (by omega : 1 ≤ r-1) (by omega)⟩

theorem Admissible.last_rates (h : Admissible u z) :
    (xParam m*u.book.p0 ≤ u.book.t0 ∧ u.book.t0 ≤ u.book.p0) ∧
    (xParam m*u.book.p1 ≤ u.book.t1 ∧ u.book.t1 ≤ u.book.p1) := by
  have hr := h.frame.hr
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  exact ⟨h.frame.last_bounds h.last (ind_range _) (decreasing_ind h.line.shifted) (t+1),
    h.frame.last_bounds h.last h.line.range h.line.dec t⟩

def highRate (wide : Bool) : Region → ℝ
  | .small => smallEnd wide
  | .medium => 13/50
  | _ => 1

theorem Admissible.interval (h : Admissible u z) (hz : marked z = true) :
    baseRate (wideSplit (m+1)) z ≤ u.book.pi ∧ u.book.pi ≤ highRate (wideSplit (m+1)) z := by
  rw [h.read_pi]
  have t := h.region
  cases z <;> first | exact t.2 | contradiction

theorem Admissible.z0_range (h : Admissible u z) (hz : marked z = true) :
    baseRate (wideSplit (m+1)) z ≤ u.book.z0 ∧ u.book.z0 ≤ highRate (wideSplit (m+1)) z / upWeight m (r-1) := by
  have hr := h.frame.hr
  obtain ⟨l,w⟩ := h.interval hz
  have e := up_pos h.frame.hm (by omega : 2 ≤ r-1)
  have f := low_pos h.frame.hm (by omega : 2 ≤ r-1)
  have v := congrArg (fun x : ℝ => x*u.book.z0) (weight_sum m (r-1))
  simp only [Book.pi,Score] at l w
  constructor
  · linarith only [v,l,mul_le_mul_of_nonneg_left h.coupled.1 f.le]
  rw [le_div_iff₀ e]
  linarith only [w,mul_nonneg f.le h.rates.2.1.1]

theorem Admissible.gain_range (h : Admissible u z) :
    0 ≤ u.book.gain ∧ u.book.gain ≤ 1 := by
  rw [h.read_gain]
  refine avg_range fun X hx => ?_
  have e := h.frame.gain_range h.line.toPair hx
  exact ⟨e.1,e.2.trans (ind_range _ _).2⟩

end Erdos1020.Slice.Traces.Moments
end
end FileRuleWeights

/- Erdos1020General/RuleLoss.lean -/
section FileRuleLoss
/-! The two exterior gaps and the upper and lower bounds for spending on marks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def piMin (m : ℕ) : ℝ := if m ≤ 3 then 1/25 else 1/(2*((m:ℝ)+1))
def awayMin (m r : ℕ) : ℝ := if m ≤ 3 then 1/30 else if 24 ≤ r then 1/20 else 1/25

theorem Admissible.floors (h : Admissible u z) :
    piMin m ≤ u.book.pi ∧ awayMin m r ≤ u.book.gain := by
  rw [h.read_pi,h.read_gain,h.exterior]
  rcases h.frame.hm.eq_or_lt with rfl | hm
  · have a := three_exterior h.frame.hr h.frame.ground h.loss
    exact ⟨a.1.le,a.2.le⟩
  obtain ⟨a,b⟩ := exterior_floors hm h.frame.hr h.frame.ground h.loss h.previous.smaller
  refine ⟨le_trans ?_ a.le,le_trans ?_ b.le⟩
  · unfold piMin piFloor
    split_ifs <;> first | omega | norm_num
  unfold awayMin wFloor
  split_ifs <;> first | omega | norm_num

namespace Book
variable (v : Book n m r)

def largest :=
  1/(r:ℝ)*(markScale n m r*v.q-markScale n m r*v.ceilingSharp) +
    paidUpper m r*v.cost0 + (1-1/(r:ℝ))*lowerDebit m r*v.cost1

def lossResidual :=
  markScale n m r*(v.ceilingSharp-v.q) -
    (paidUpper m r*(2*v.cost0-feeTop m r*v.t0) + lowerDebit m r*(2*v.cost1-feeLow m r*v.t1))

def lastResidual := v.ceilingSharp-v.sep - singleCharge m r v.p0 v.p1 / markScale n m r

end Book

theorem Admissible.budget (h : Admissible u z) :
    feeTop m r*u.book.t0 ≤ u.book.cost0 ∧ feeLow m r*u.book.t1 ≤ u.book.cost1 :=
  h.frame.fees h.line

theorem Admissible.lossResidual (h : Admissible u z) : 0 ≤ u.book.lossResidual := by
  rw [Book.lossResidual,h.ceilingSharp,h.read_q]
  exact sub_nonneg.mpr (h.frame.sum_loss h.line).1

theorem Admissible.largest (h : Admissible u z) : 0 ≤ u.book.largest := by
  have hr := h.frame.hr
  have a := (h.frame.sum_loss h.line).2
  rw [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one] at a
  rw [Book.largest,h.ceilingSharp,h.read_q]
  change 0 ≤ 1/(r:ℝ)*(markScale n m r*markMean m r u.M u.G u.H -
      markScale n m r*pointCap m r u.G u.H) +
    paidUpper m r*lossTop m r u.T u.G u.H +
    (1-1/(r:ℝ))*lowerDebit m r*lossLow m r u.T u.G u.H
  have rp : 0 < (r:ℝ) := by positivity
  field_simp
  linarith only [a]

theorem Admissible.lastResidual (h : Admissible u z) : 0 ≤ u.book.lastResidual := by
  rw [Book.lastResidual,h.ceilingSharp,sub_nonneg,div_le_iff₀ h.scale_pos,mul_comm _ (markScale n m r)]
  exact h.frame.mark_charge h.line.toPair h.last.mem

end Erdos1020.Slice.Traces.Moments
end
end FileRuleLoss
