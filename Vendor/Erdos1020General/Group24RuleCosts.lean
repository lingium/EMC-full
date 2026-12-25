module

public import Vendor.Erdos1020General.Group23RuleStates

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/RuleCosts.lean -/
section FileRuleCosts
/-! All 147 scalar bounds from exterior loss, including their interval products. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def costHead (z : Region) :=
  [v.z0,1-v.z0,v.z1,1-v.z1,v.t0,1-v.t0,v.t1,1-v.t1,v.p0,1-v.p0,v.p1,1-v.p1,
   v.p0-v.t0,v.t0-xParam m*v.p0,v.p1-v.t1,v.t1-xParam m*v.p1,v.p1-v.p0,
   v.pi-piMin m,(v.pi-baseRate (wideSplit (m+1)) z)*(highRate (wideSplit (m+1)) z-v.pi),(v.q-v.sep)*(topCap n m r z-v.q),v.largest]

def lossList (z : Region) :=
  [v.cost0-feeTop m r*v.t0,v.cost1-feeLow m r*v.t1,v.lossResidual,
   v.z0-v.z1,v.t1-v.t0,v.pi-baseRate (wideSplit (m+1)) z,highRate (wideSplit (m+1)) z-v.pi,v.z0-baseRate (wideSplit (m+1)) z,
   highRate (wideSplit (m+1)) z/upWeight m (r-1)-v.z0,1-v.z0-v.p0,1-v.z1-v.p1,topCap n m r z-v.q,
   v.lastResidual,v.gain-awayMin m r]

def scalarList (z : Region) :=
  [1,v.e-eLo (m+1) r z,eHi (m+1) r z-v.e,v.energy-vLo (m+1) r z,vHi (m+1) r z-v.energy,
   topCap n m r z-v.q,v.q,v.pi-baseRate (wideSplit (m+1)) z,highRate (wideSplit (m+1)) z-v.pi]

def costs (z : Region) : Panel :=
  ⟨v.costHead z ++ (v.lossList z).flatMap (fun x => (v.scalarList z).map (x*·)),[]⟩

end Book

theorem Admissible.q_le (h : Admissible u z) : u.book.q ≤ topCap n m r z :=
  h.ordering.2.2.2.2.2.trans h.upperCap

theorem Admissible.costHead (h : Admissible u z) (hz : marked z = true) :
    ∀ x ∈ u.book.costHead z, 0 ≤ x := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,i⟩,⟨j,k⟩,l,t⟩ := h.rates
  obtain ⟨⟨o,p⟩,q,w⟩ := h.last_rates
  obtain ⟨al,be⟩ := h.interval hz
  simp only [Book.costHead,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨a,sub_nonneg.mpr b,c,sub_nonneg.mpr d,e,sub_nonneg.mpr f,g,sub_nonneg.mpr i,
    j,sub_nonneg.mpr k,l,sub_nonneg.mpr t,sub_nonneg.mpr p,sub_nonneg.mpr o,
    sub_nonneg.mpr w,sub_nonneg.mpr q,sub_nonneg.mpr h.coupled.2.2.1,sub_nonneg.mpr h.floors.1,
    mul_nonneg (sub_nonneg.mpr al) (sub_nonneg.mpr be),
    mul_nonneg (sub_nonneg.mpr h.ordering.2.2.2.2.1) (sub_nonneg.mpr h.q_le),
    h.largest,fun _ => trivial⟩

theorem Admissible.lossList (h : Admissible u z) (hz : marked z = true) :
    ∀ x ∈ u.book.lossList z, 0 ≤ x := by
  obtain ⟨a,b,_,c,d⟩ := h.coupled
  obtain ⟨l,t⟩ := h.interval hz
  obtain ⟨e,f⟩ := h.z0_range hz
  simp only [Book.lossList,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨sub_nonneg.mpr h.budget.1,sub_nonneg.mpr h.budget.2,h.lossResidual,
    sub_nonneg.mpr a,sub_nonneg.mpr b,sub_nonneg.mpr l,sub_nonneg.mpr t,sub_nonneg.mpr e,
    sub_nonneg.mpr f,sub_nonneg.mpr c,sub_nonneg.mpr d,sub_nonneg.mpr h.q_le,
    h.lastResidual,sub_nonneg.mpr h.floors.2,fun _ => trivial⟩

theorem Admissible.scalarList (h : Admissible u z) (hz : marked z = true) :
    ∀ x ∈ u.book.scalarList z, 0 ≤ x := by
  obtain ⟨a,b,c,d⟩ := h.bounds
  obtain ⟨l,t⟩ := h.interval hz
  simp only [Book.scalarList,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨zero_le_one,sub_nonneg.mpr a,sub_nonneg.mpr b,sub_nonneg.mpr c,sub_nonneg.mpr d,
    sub_nonneg.mpr h.q_le,h.ordering.1,sub_nonneg.mpr l,sub_nonneg.mpr t,fun _ => trivial⟩

theorem Admissible.costs (h : Admissible u z) (hz : marked z = true) :
    (u.book.costs z).holds := by
  refine ⟨?_,fun a ha => by cases ha⟩
  rw [Book.costs,List.forall_mem_append]
  refine ⟨h.costHead hz,?_⟩
  intro x hx
  obtain ⟨y,hy,hyx⟩ := List.mem_flatMap.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hyx
  exact mul_nonneg (h.lossList hz y hy) (h.scalarList hz w hw)

theorem costFits (v : Book n m r) (z : Region) : (v.costs z).fits 147 [] := ⟨rfl,rfl⟩

def costRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.costs z).rows []

end Erdos1020.Slice.Traces.Moments
end
end FileRuleCosts

/- Erdos1020General/RuleRefusal.lean -/
section FileRuleRefusal
/-! The selector refusal mean, secant costs and variance constraint. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def refusal := v.get .rmean

def secant (d : ℕ) :=
  Score m (r-1)
    (lineCost m 0 (failure m (r-1) ^ d) v.t0 v.p0)
    (lineCost m 0 (lowerFail m (r-1) ^ d) v.t1 v.p1)

def refusals (z : Region) : Panel :=
  let c := lowWeight m (r-1)-slope m*v.refusal
  ⟨[v.refusal,v.secant 1-v.refusal,c],
    [⟨3,refusalMatrix (v.secant 2) v.refusal c (markCost m (baseRate (wideSplit (m+1)) z))⟩]⟩

end Book

theorem Admissible.secant (h : Admissible u z) (d : ℕ) :
    u.book.secant d = refusalCap m (r-1) d u.M u.T u.last u.G u.H := by
  have hr := h.frame.hr
  unfold refusalCap
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rfl

theorem Admissible.refusals (h : Admissible u z) : (u.book.refusals z).holds := by
  obtain ⟨a,b,c,d⟩ := h.selector
  simp only [Panel.holds,Book.refusals,h.secant,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨⟨a,sub_nonneg.mpr b,sub_nonneg.mpr c,fun _ => trivial⟩,d,fun _ => trivial⟩

theorem refusalFits (v : Book n m r) (z : Region) : (v.refusals z).fits 3 [3] := ⟨rfl,rfl⟩

def selectorRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.refusals z).rows []

end Erdos1020.Slice.Traces.Moments
end
end FileRuleRefusal

/- Erdos1020General/RuleSite.lean -/
section FileRuleSite
/-! Read a zeroth or first mark bin as a uniform row of the relevant exterior size. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def level (r : ℕ) (l : Bool) := if l then r-1 else r
def siteTag (l bad : Bool) : Tag :=
  if l then (if bad then .q else .h) else (if bad then .d else .g)

def Setup.layerFn (u : Setup n m r) (l : Bool) := if l then u.H else ind u.G

def Setup.siteFn (u : Setup n m r) (l bad : Bool) (X : Row n) :=
  if bad then 1-u.layerFn l X else u.layerFn l X

def outSize (m r : ℕ) := ((m:ℝ)+1)*(r-1)

theorem Admissible.out_size (h : Admissible u z) : outSize m r = u.T.card := by
  have hr := h.frame.hr
  rw [h.frame.pop,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  rfl

theorem Admissible.level_range (h : Admissible u z) (l : Bool) :
    2 ≤ level r l ∧ level r l ≤ u.T.card := by
  have a := h.frame.hr
  have b := h.frame.room
  cases l <;> simp only [Moments.level,↓reduceIte,Bool.false_eq_true] <;> omega

theorem Admissible.read_site (h : Admissible u z) (l bad : Bool) {d : ℕ}
    (hd : d ≤ 1) (j : ℕ) (p : List ℕ) :
    u.book.bin (siteTag l bad) d j (.raw p) =
      block (level r l) d u.M (fun X =>
        u.siteFn l bad X * (markValue u.M u.c X^j * monomial u.c p X)) u.T := by
  have a := (h.level_range l).1
  have b := h.frame.hm
  have e := zone_fixed h.frame.order.disjoint h.frame.all
    (by rw [h.frame.size]; omega : d ≤ min (level r l) u.M.card) (h.level_range l).2
    (fun X => u.siteFn l bad X * (markValue u.M u.c X^j * monomial u.c p X))
  rw [← e,read_bin]
  cases l <;> simp only [level,↓reduceIte,Bool.false_eq_true]
  · rw [← JointAvg.upper]
    cases bad <;> rfl
  rw [← JointAvg.lower h.frame.within.le]
  cases bad <;> rfl

theorem Admissible.no_mark (h : Admissible u z) (l bad : Bool) (p : List ℕ) :
    u.book.bin (siteTag l bad) 0 0 (.raw p) =
      avg (layer (level r l) u.T) (fun X => u.siteFn l bad X * monomial u.c p X) := by
  simp only [h.read_site l bad (Nat.zero_le 1),block_zero,pow_zero,one_mul]

theorem Admissible.one_mark (h : Admissible u z) (l bad : Bool) (j : ℕ) (p : List ℕ) :
    u.book.bin (siteTag l bad) 1 j (.raw p) =
      withMark (level r l) u.M u.T (fun i X =>
        u.siteFn l bad X * (u.c i^j * monomial u.c p X)) := by
  rw [h.read_site l bad le_rfl,one_block]
  refine avg_congr fun i hi => avg_congr fun X hx => ?_
  have e : u.M ∩ insert i X = {i} := by
    have d := h.frame.order.disjoint.mono_right (mem_powersetCard.mp hx).1
    ext a
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun ⟨ha,t⟩ => t.resolve_right (disjoint_left.mp d ha),
      by rintro rfl; exact ⟨hi,Or.inl rfl⟩⟩
  simp only [markValue,e,lin,sum_singleton]

theorem Admissible.marked_sum (h : Admissible u z) (l bad : Bool) (j : ℕ) :
    u.book.bin (siteTag l bad) 1 0 (.raw [j]) - u.book.bin (siteTag l bad) 1 j (.raw []) =
      withMark (level r l) u.M u.T
        (fun i X => u.siteFn l bad X * (power u.c j X-u.c i^j)) := by
  simp only [h.one_mark,mono_single,show monomial u.c [] = fun _ => 1 by rfl,
    pow_zero,one_mul,mul_one,withMark,mul_sub,avg_sub]

end Erdos1020.Slice.Traces.Moments
end
end FileRuleSite

/- Erdos1020General/RuleSum.lean -/
section FileRuleSum
/-! Power sums of label links, hits and last-mark costs, including degree zero. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def missed (l : Bool) (j : ℕ) := v.bin (siteTag l true) 1 j (.raw [])

def occupied (l bad : Bool) (j : ℕ) :=
  v.bin (siteTag l bad) 1 0 (.raw [j]) - v.bin (siteTag l bad) 1 j (.raw [])

def linked (l one : Bool) (j : ℕ) :=
  if one then outSize m r / ((level r l - 1:ℕ):ℝ) * v.occupied l false j
  else outSize m r / (level r l:ℝ) * v.bin (siteTag l false) 0 0 (.raw [j])

end Book

def Setup.linkedFn (u : Setup n m r) (l one : Bool) :=
  if one then markedLink (level r l) u.M (u.layerFn l) u.T
  else link (level r l) (u.layerFn l) u.T

def sitePower (T : Row n) (c f : Fin n → ℝ) (j : ℕ) := ∑ i ∈ T, c i^j*f i

theorem Admissible.read_missed (h : Admissible u z) (l : Bool) (j : ℕ) :
    u.book.missed l j = withMark (level r l) u.M u.T (fun i X => u.c i^j*(1-u.layerFn l X)) := by
  rw [Book.missed,h.one_mark]
  refine avg_congr fun i _ => avg_congr fun X _ => ?_
  simp only [Setup.siteFn,↓reduceIte,show monomial u.c [] = fun _ => 1 by rfl,one_mul,mul_comm]

theorem Admissible.hit_sum (h : Admissible u z) (l : Bool) (j : ℕ) :
    u.book.occupied l true j =
      sitePower u.T u.c (hitCost (level r l) u.M (u.layerFn l) u.T) j := by
  rw [Book.occupied,h.marked_sum,sitePower,hit_lin h.frame.order.disjoint (h.level_range l).1 _
    (fun i => u.c i^j)]
  rfl

theorem Admissible.link_sum (h : Admissible u z) (l one : Bool) (j : ℕ) :
    u.book.linked l one j = sitePower u.T u.c (u.linkedFn l one) j := by
  have t := (h.level_range l).1
  have b := Finset.card_pos.mpr h.frame.nonempty.2
  rw [Book.linked,h.out_size,sitePower,Setup.linkedFn]
  cases one <;> simp only [↓reduceIte,Bool.false_eq_true]
  · rw [h.no_mark,mono_single,
      sum_links (by omega : 1 ≤ level r l) b _ (fun i => u.c i^j)]
    rfl
  rw [Book.occupied,h.marked_sum,
    marked_lin h.frame.order.disjoint t b _ (fun i => u.c i^j)]
  rfl

theorem Admissible.mark_order (h : Admissible u z) (l : Bool) :
    0 ≤ u.book.q*u.book.missed l 0-u.book.missed l 1 := by
  have hdec : Decreasing (u.layerFn l) := by
    cases l
    · exact decreasing_ind h.line.shifted
    exact h.line.dec
  have e := mark_cov hdec (h.frame.ordered h.line.toPair) h.frame.order.disjoint h.frame.nonempty.1
    (level r l)
  rw [mark_lin] at e
  have a : u.book.missed l 0 = single (level r l) u.M (u.layerFn l) u.T := by
    simp only [h.read_missed,single,one_block,pow_zero,one_mul]
  rw [a,h.read_q,h.read_missed,sub_nonneg]
  simp only [pow_one]
  exact e

end Erdos1020.Slice.Traces.Moments
end
end FileRuleSum

/- Erdos1020General/RuleDebit.lean -/
section FileRuleDebit
/-! The weighted remainders on the marks and on their complement. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def markDebit (j : ℕ) :=
  v.ceilingSharp*v.mark j-v.mark (j+1)-singleCharge m r (v.missed false j) (v.missed true j)

def volume (j : ℕ) := v.tail j / kap n r

def exteriorPay (j : ℕ) :=
  v.ceilingSharp*v.tail j-v.tail (j+1) -
    (offUnit m r * ((1-lowWeight m r*xParam m*(1/(r:ℝ)))*v.volume j -
      offGain m r (v.linked false false j) (v.linked true false j)) +
      singleCharge m r (v.occupied false true j) (v.occupied true true j))

end Book

theorem Admissible.volume (h : Admissible u z) (j : ℕ) :
    u.book.volume j = ∑ i ∈ u.T, u.c i^j := by
  rw [Book.volume,h.read_tail,powMass,mul_div_cancel_left₀ _ h.frame.kap_pos.ne']

theorem Admissible.markDebit (h : Admissible u z) (j : ℕ) :
    u.book.markDebit j = sitePower u.M u.c (markRest m r u.T u.G u.H) j := by
  rw [Book.markDebit,sitePower,h.frame.mark_moment u.G u.H (fun i => u.c i^j),h.ceilingSharp,
    h.read_missed,h.read_missed,read_mark,read_mark]
  simp only [level,Setup.layerFn,↓reduceIte,Bool.false_eq_true,powMass,lin,pow_succ]
  unfold Setup.c
  ring

theorem Admissible.exteriorPay (h : Admissible u z) (j : ℕ) :
    u.book.exteriorPay j = sitePower u.T u.c (exteriorRest m r u.M u.T u.G u.H) j := by
  rw [Book.exteriorPay,h.ceilingSharp,h.volume,h.read_tail,h.read_tail,h.link_sum,
    h.link_sum,h.hit_sum,h.hit_sum]
  simp only [level,Setup.linkedFn,Setup.layerFn,↓reduceIte,Bool.false_eq_true,
    sitePower,powMass,offGain,singleCharge,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold exteriorRest offCost offGain singleCharge Setup.c
  rw [pow_succ]
  ring

theorem site_gram {w c : Fin n → ℝ} {a b : ℝ} (hw : ∀ i ∈ M, 0 ≤ w i)
    (lo : ∀ i ∈ M, a ≤ c i) (hi : ∀ i ∈ M, c i ≤ b) (f : Fin 2 → ℕ) :
    (labelSheet (sitePower M c w) f).holds ∧ (upperSheet (sitePower M c w) b f).holds ∧
      (lowerSheet (sitePower M c w) a f).holds := by
  have t := label_gram hw (fun i x => c x ^ f i)
  have l := label_gram (S := M) (w := fun i => w i*(c i-a))
    (fun i k => mul_nonneg (hw i k) (sub_nonneg.mpr (lo _ k))) (fun i x => c x ^ f i)
  have g := label_gram (S := M) (w := fun i => w i*(b-c i))
    (fun i k => mul_nonneg (hw i k) (sub_nonneg.mpr (hi _ k))) (fun i x => c x ^ f i)
  refine ⟨Eq.mp (congrArg Positive ?_) t,Eq.mp (congrArg Positive ?_) g,Eq.mp (congrArg Positive ?_) l⟩
  all_goals
    ext i j
    simp only [labelGram,labelSheet,upperSheet,lowerSheet,sitePower,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [pow_add]
    ring

def Book.markDebitTests (v : Book n m r) (z : Region) :=
  [labelSheet v.markDebit ![0,1],upperSheet v.markDebit (topCap n m r z) ![0,1],
   lowerSheet v.markDebit v.sep ![0,1]]

theorem Admissible.markDebitTests (h : Admissible u z) :
    ∀ a ∈ u.book.markDebitTests z, a.holds := by
  have hm := h.frame.hm
  have s : ∀ i ∈ u.M, 0 ≤ markRest m r u.T u.G u.H i := by
    intro i hi
    rw [markRest,sub_nonneg,div_le_iff₀ (by positivity : 0 < (m:ℝ)),mul_right_comm]
    exact h.frame.mark_charge h.line.toPair hi
  obtain ⟨a,b,c⟩ := site_gram s h.separates.1.1 (fun i _ => (h.caps i).2) ![0,1]
  simp only [Book.markDebitTests,funext h.markDebit,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨a,b,c,fun _ => trivial⟩

end Erdos1020.Slice.Traces.Moments
end
end FileRuleDebit

/- Erdos1020General/RuleCover.lean -/
section FileRuleCover
/-! Both link costs, before and after averaging over exterior labels. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def omitRate (m r : ℕ) (l : Bool) :=
  1-((level r l-1:ℕ):ℝ)/outSize m r

namespace Book
variable (v : Book n m r)

def cover (sharp : Bool) (w a b : ℝ) :=
  let u := (w*v.t0-a)/omitRate m r false
  let t := (w*v.t1-b)/omitRate m r true
  let p := (v.p0+omitRate m r false-1)/omitRate m r false
  let q := (v.p1+omitRate m r true-1)/omitRate m r true
  if sharp then sharpBill m (r-1) u t (w*p) (w*q)
  else coarseBill m (r-1) u t

def linkCap (sharp : Bool) :=
  v.ceilingSharp - eta n m r*(1-lowWeight m r*xParam m*(1/(r:ℝ))) +
    eta n m r*conversion m r*v.cover sharp 1 0 0

def linkPay (sharp : Bool) (j : ℕ) :=
  kap n r *
    (v.cover sharp (v.volume j) (v.occupied false true j) (v.occupied true true j) -
    ((1-lowerFail (m+1) (r-1))*v.linked false false j +
      lowerFail (m+1) (r-1)*v.linked true false j))

end Book

theorem Admissible.omitRate_eq (h : Admissible u z) (l : Bool) :
    omitRate m r l = omitProb (level r l) u.T := by
  rw [omitRate,h.out_size,omitProb]

theorem Admissible.linkCap (h : Admissible u z) (sharp : Bool) (i : Fin n) (hi : i ∈ u.T) :
    u.c i ≤ u.book.linkCap sharp := by
  have hr := h.frame.hr
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have e := h.frame.site_ceiling h.line.toPair h.last h.previous.ranks hi sharp
  rw [Book.linkCap,h.ceilingSharp]
  simp only [Book.cover,h.omitRate_eq,one_mul]
  exact e

theorem Admissible.sharpPay {t : ℕ} {u : Setup n m (t+1)}
    (h : Admissible u z) (sharp : Bool) (j : ℕ) :
    u.book.linkPay sharp j =
      sitePower u.T u.c (linkRest m t u.M u.T u.last u.G u.H sharp) j := by
  rw [Book.linkPay,Book.cover,h.omitRate_eq,h.omitRate_eq,h.volume,h.hit_sum,h.hit_sum,
    h.link_sum,h.link_sum]
  cases sharp <;>
    simp only [level,Setup.linkedFn,Setup.layerFn,↓reduceIte,Bool.false_eq_true,Nat.add_sub_cancel,
      sitePower,sharpBill,coarseBill,siteCharge,lineCost,
      mul_sum,sum_mul,sum_div,← sum_add_distrib,← sum_sub_distrib] <;>
    refine sum_congr rfl fun i _ => ?_
  all_goals
    simp only [linkRest,bills,siteGain,afterLast,afterCost,sharpBill,coarseBill,siteCharge,lineCost,
      ↓reduceIte,Bool.false_eq_true,Book.t0,Book.t1,Book.p0,Book.p1,Setup.book,Key.value,Nat.add_sub_cancel]
    ring

end Erdos1020.Slice.Traces.Moments
end
end FileRuleCover

/- Erdos1020General/RuleLinks.lean -/
section FileRuleLinks
/-! Degree-zero rescaling and the six matrices of pointwise costs. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def rescale (r : ℕ) (i : Fin 3) : ℝ := if i.val = 0 then 1/(r:ℝ) else 1

def siteSheet (r : ℕ) (P : ℕ → ℝ) : Sheet :=
  ⟨3,fun i j => rescale r i * rescale r j * P (i.val+j.val)⟩

def Supported (r : ℕ) (P : ℕ → ℝ) :=
  0 ≤ 1/(r:ℝ)*P 0 ∧ (siteSheet r P).holds

theorem site_supported (r : ℕ) {w c : Fin n → ℝ} (hw : ∀ i ∈ T, 0 ≤ w i) :
    Supported r (sitePower T c w) := by
  constructor
  · exact mul_nonneg (by positivity)
      (sum_nonneg fun i hi => mul_nonneg (by simp) (hw i hi))
  have g := label_gram hw (fun i x => rescale r i * c x ^ i.val)
  refine Eq.mp (congrArg Positive ?_) g
  ext i j
  simp only [siteSheet,labelGram,sitePower,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [pow_add]
  ring

theorem Admissible.exterior_support (h : Admissible u z) : Supported r u.book.exteriorPay := by
  rw [funext h.exteriorPay]
  exact site_supported _ fun _ hi => sub_nonneg.mpr (h.frame.off_charge h.line.toPair hi)

theorem Admissible.link_support (h : Admissible u z) (sharp : Bool) :
    Supported r (u.book.linkPay sharp) := by
  have hr := h.frame.hr
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [funext (h.sharpPay sharp)]
  exact site_supported _ fun _ hi => mul_nonneg h.frame.kap_pos.le (sub_nonneg.mpr
    (h.frame.site_counted h.line.toPair h.last h.previous.ranks hi sharp))

def Book.linkPanel (v : Book n m r) (z : Region) : Panel :=
  ⟨[v.linkCap true-v.cut,v.linkCap false-v.cut,
    1/(r:ℝ)*v.exteriorPay 0,1/(r:ℝ)*v.linkPay false 0,1/(r:ℝ)*v.linkPay true 0],
    [siteSheet r v.exteriorPay,siteSheet r (v.linkPay false),siteSheet r (v.linkPay true)] ++
      v.markDebitTests z⟩

theorem Admissible.linkPanel (h : Admissible u z) : (u.book.linkPanel z).holds := by
  have a := h.exterior_support
  have b := h.link_support false
  have c := h.link_support true
  simp only [Panel.holds,Book.linkPanel,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies]
  exact ⟨⟨sub_nonneg.mpr (h.linkCap true _ h.next.mem),
    sub_nonneg.mpr (h.linkCap false _ h.next.mem),a.1,b.1,c.1,fun _ => trivial⟩,
    ⟨a.2,b.2,c.2,fun _ => trivial⟩,h.markDebitTests⟩

theorem linkFits (v : Book n m r) (z : Region) : (v.linkPanel z).fits 5 [3,3,3,2,2,2] :=
  ⟨rfl,rfl⟩

def linkRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.linkPanel z).rows []

end Erdos1020.Slice.Traces.Moments
end
end FileRuleLinks

/- Erdos1020General/RuleOrdered.lean -/
section FileRuleOrdered
/-! Ordered exterior links on both layers, and ordered costs on the marks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def linkSize (r : ℕ) (l one : Bool) : ℝ :=
  if one then ((level r l - 1:ℕ):ℝ) else level r l

def Book.linkCov (v : Book n m r) (l one : Bool) (j : ℕ) :=
  linkSize r l one * (v.linked l one j / outSize m r -
    (v.volume j / outSize m r)*(v.linked l one 0 / outSize m r))

theorem Admissible.linkCov (h : Admissible u z) (l one : Bool) (j : ℕ) :
    u.book.linkCov l one j =
      linkSize r l one * pairCov u.T (fun i => u.c i^j) (u.linkedFn l one) := by
  simp only [Book.linkCov,h.out_size,h.link_sum,h.volume,sitePower,pow_zero,one_mul,pairCov,avg]

theorem Admissible.link_order (h : Admissible u z) (l one : Bool) :
    OrderedMoments u.T u.c (u.linkedFn l one) (-baseCap n m r z) u.book.cut := by
  have a := (box_endpoints h.region).2.1
  cases l
  · have t := h.frame.cut_links h.line h.next a
    cases one
    · exact t.1
    exact t.2
  have t := h.frame.lower_cut_links h.line h.next a
  cases one
  · exact t.1
  exact t.2

def Book.orderedList (v : Book n m r) (z : Region) (l one : Bool) :=
  let a := v.linkCov l one 1
  let b := v.linkCov l one 2
  [a,(v.cut+v.meanTail)*a-b,b-(-baseCap n m r z+v.meanTail)*a]

theorem Admissible.orderedList (h : Admissible u z) (l one : Bool) :
    ∀ x ∈ u.book.orderedList z l one, 0 ≤ x := by
  obtain ⟨a,b,c⟩ := h.link_order l one
  have size : 0 ≤ linkSize r l one := by cases one <;> exact Nat.cast_nonneg _
  simp only [Book.orderedList,h.linkCov,h.meanTail,pow_one,List.forall_mem_cons,
    List.not_mem_nil,false_implies]
  refine ⟨mul_nonneg size a,sub_nonneg.mpr ?_,sub_nonneg.mpr ?_,fun _ => trivial⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left c size
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left b size

def Book.layerOrder (v : Book n m r) (z : Region) (l : Bool) :=
  v.orderedList z l false ++ v.orderedList z l true ++ [v.q*v.missed l 0-v.missed l 1]

theorem Admissible.layerOrder (h : Admissible u z) (l : Bool) :
    ∀ x ∈ u.book.layerOrder z l, 0 ≤ x := by
  simp only [Book.layerOrder,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies]
  exact ⟨⟨h.orderedList l false,h.orderedList l true⟩,h.mark_order l,fun _ => trivial⟩

def Book.orderPanel (v : Book n m r) (z : Region) : Panel :=
  ⟨v.layerOrder z false ++ v.layerOrder z true,[]⟩

theorem Admissible.orderPanel (h : Admissible u z) : (u.book.orderPanel z).holds :=
  ⟨List.forall_mem_append.mpr ⟨h.layerOrder false,h.layerOrder true⟩,fun _ ha => by cases ha⟩

theorem orderFits (v : Book n m r) (z : Region) : (v.orderPanel z).fits 14 [] := ⟨rfl,rfl⟩

def orderRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.orderPanel z).rows []

end Erdos1020.Slice.Traces.Moments
end
end FileRuleOrdered

/- Erdos1020General/RuleCubics.lean -/
section FileRuleCubics
/-! Cubic bounds with either endpoint of the cut and two choices of upper cap. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def cubic (w C : ℝ) :=
  let d := -Traces.ratio m r*C
  2*d*v.energy+(C-d)^2*markScale n m r*v.q+
    w*(v.energy-markScale n m r*(1+Traces.ratio m r)*C^2) - v.S 3

def cubic0 (w C : ℝ) :=
  C^2*markScale n m r*v.q+w*(v.energy-markScale n m r*C^2) - v.S 3

def cutList (z : Region) (w : ℝ) :=
  let C := topCap n m r z
  let a := v.energy-vLo (m+1) r z
  let b := vHi (m+1) r z-v.energy
  [v.cubic w C,v.cubic0 w C,v.cubic w v.ceilingSharp,(w-v.meanTail)*(v.q-w),
    a*(w-bottomMark n m r z),a*(C-w),b*(w-bottomMark n m r z),b*(C-w)]

def cubicList (z : Region) :=
  v.cutList z v.sep ++ v.cutList z v.cut ++
    [v.cut*v.tail 2-v.tail 3,v.linkCap false*v.tail 2-v.tail 3]

end Book

theorem Admissible.cubics (h : Admissible u z) {w C : ℝ} (s : Separates u.M u.T u.c w)
    (hi : ∀ i ∈ u.M, u.c i ≤ C) :
    0 ≤ u.book.cubic w C ∧ 0 ≤ u.book.cubic0 w C := by
  simp only [Book.cubic,Book.cubic0,read_energy,read_S,h.read_q,sub_nonneg]
  exact ⟨h.frame.cubic (zero_sum u) s hi,h.frame.cubic_zero (zero_sum u) s hi⟩

theorem Admissible.cutList (h : Admissible u z) {w : ℝ} (s : Separates u.M u.T u.c w)
    (l : u.book.meanTail ≤ w) (t : w ≤ u.book.q) :
    ∀ x ∈ u.book.cutList z w, 0 ≤ x := by
  obtain ⟨a,b⟩ := h.cubics s fun i _ => (h.caps i).2
  have c := (h.cubics s fun i _ => (h.pointBounds i).2.1).1
  have d := sub_nonneg.mpr (h.ordering.2.1.trans l)
  have e := sub_nonneg.mpr (t.trans h.q_le)
  have f := sub_nonneg.mpr h.bounds.2.2.1
  have g := sub_nonneg.mpr h.bounds.2.2.2
  simp only [Book.cutList,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨a,b,c,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t),
    mul_nonneg f d,mul_nonneg f e,mul_nonneg g d,mul_nonneg g e,fun _ => trivial⟩

theorem Admissible.cubicList (h : Admissible u z) : ∀ x ∈ u.book.cubicList z, 0 ≤ x := by
  obtain ⟨_,_,a,b,c,_⟩ := h.ordering
  have p := h.frame.kap_pos.le
  simp only [Book.cubicList,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies]
  refine ⟨⟨h.cutList h.separates.1 (a.trans b) c,h.cutList h.separates.2 a (b.trans c)⟩,
    sub_nonneg.mpr ?_,sub_nonneg.mpr ?_,fun _ => trivial⟩
  · rw [h.read_tail,h.read_tail]
    exact end_cubic p h.separates.2.2
  rw [h.read_tail,h.read_tail]
  exact end_cubic p (h.linkCap false)

end Erdos1020.Slice.Traces.Moments
end
end FileRuleCubics

/- Erdos1020General/RuleCenter.lean -/
section FileRuleCenter
/-! Center the exterior moments and certify the three scalar inequalities and the matrix. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def third := v.tail 3-3*v.meanTail*v.tail 2+2*v.meanTail^2*v.tail 1
def fourth := v.tail 4-4*v.meanTail*v.tail 3+6*v.meanTail^2*v.tail 2-3*v.meanTail^3*v.tail 1

def centerList (z : Region) :=
  let J := baseCap n m r z
  let d := v.meanTail
  [v.third+J*v.va,(v.cut-d)*v.va-v.third,
   (v.cut-J-2*d)*v.third+(v.cut-d)*(J+d)*v.va-v.fourth]

def centerSheet : Sheet := ⟨2,![![v.va,v.third],![v.third,v.fourth]]⟩

def spreadPanel (z : Region) : Panel := ⟨v.cubicList z ++ v.centerList z,[v.centerSheet]⟩

end Book

theorem Admissible.third (h : Admissible u z) :
    u.book.third = powMass (kap n r) u.T (moved u.c (avg u.T u.c)) 3 := by
  simp only [Book.third,h.read_tail,h.meanTail]
  exact (centered_three _ _ _).symm

theorem Admissible.fourth (h : Admissible u z) :
    u.book.fourth = powMass (kap n r) u.T (moved u.c (avg u.T u.c)) 4 := by
  simp only [Book.fourth,h.read_tail,h.meanTail]
  exact (centered_four _ _ _).symm

theorem Admissible.centerSheet (h : Admissible u z) : u.book.centerSheet.holds := by
  have t := pow_gram h.frame.kap_pos.le u.T (moved u.c (avg u.T u.c)) ![1,2]
  rw [Book.centerSheet,h.third,h.fourth,h.va,spread]
  refine Eq.mp (congrArg Positive ?_) t
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Admissible.centerList (h : Admissible u z) : ∀ x ∈ u.book.centerList z, 0 ≤ x := by
  have a := centered_ends h.frame.kap_pos.le (fun i (_ : i ∈ u.T) => (h.caps i).1)
    h.separates.2.2 (avg u.T u.c)
  have f := h.va
  unfold spread at f
  simp only [← h.third,← h.fourth,← f] at a
  rw [← h.meanTail] at a
  obtain ⟨b,c,d⟩ := a
  have s : u.book.meanTail ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr h.frame.ratio_bounds.1.le) h.ordering.1
  simp only [Book.centerList,List.forall_mem_cons,List.not_mem_nil,false_implies]
  refine ⟨?_,sub_nonneg.mpr c,sub_nonneg.mpr ?_,fun _ => trivial⟩
  · linarith only [b,mul_nonpos_of_nonpos_of_nonneg s h.split.2.1]
  linarith only [d]

theorem Admissible.spreadPanel (h : Admissible u z) : (u.book.spreadPanel z).holds := by
  simp only [Panel.holds,Book.spreadPanel,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies]
  exact ⟨⟨h.cubicList,h.centerList⟩,h.centerSheet,fun _ => trivial⟩

theorem spreadFits (v : Book n m r) (z : Region) : (v.spreadPanel z).fits 21 [2] := ⟨rfl,rfl⟩

def spreadRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.spreadPanel z).rows []

end Erdos1020.Slice.Traces.Moments
end
end FileRuleCenter

/- Erdos1020General/RuleCount.lean -/
section FileRuleCount
/-! The linear count projection and covariances for the two count indicators. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def frequency (m r : ℕ) (i : Fin 2) :=
  if i = 0 then failure (m+1) r else lowerFail (m+1) r

def countVar (n m r : ℕ) :=
  markScale n m r*(1-1/(r:ℝ)/siteScale n r)

def countProj (n m r : ℕ) (i : Fin 2) :=
  frequency m r i * ((i.val:ℝ)-1/siteScale n r)

def countCov (m r : ℕ) (i j : Fin 2) :=
  frequency m r i*((if i.val=j.val then 1 else 0)-frequency m r j)

def countFirst (n m r : ℕ) (i j : Fin 2) :=
  countProj n m r i * countProj n m r j / countVar n m r

namespace Book
variable (v : Book n m r)

def projBase (i : Fin 2) :=
  if i = 0 then
    (lowWeight (m+1) r*markScale n m r*v.q-lowWeight m r*v.get .anchor)/upWeight m r
  else v.get .anchor

def countMatrix : Sheet :=
  ⟨3,![![countVar n m r,v.projBase 0,v.projBase 1],
       ![v.projBase 0,v.baseL 0 0,v.baseL 0 1],
       ![v.projBase 1,v.baseL 1 0,v.baseL 1 1]]⟩

def projCross (i j : Fin 2) := countProj n m r i * v.projBase j / countVar n m r

def covCross (i j : Fin 2) :=
  frequency m r i * (v.bin (baseKind j) i.val 0 (.raw [])-v.raw (baseKind j) [])

end Book

theorem Admissible.projBase (h : Admissible u z) (i : Fin 2) :
    u.book.projBase i = cov r (active r u.G u.H i) (number u.M) := by
  rw [Book.projBase,h.read_q]
  fin_cases i
  · exact (h.frame.upper_count u.G u.H).symm
  rfl

theorem Admissible.countMatrix (h : Admissible u z) : u.book.countMatrix.holds := by
  have hr := h.frame.hr
  have e := count_linear u.M r u.G u.H
  have t := number_gram (by omega : 1 ≤ r) h.frame.within u.M
  simp only [Book.countMatrix,h.baseL,h.projBase,countVar,← h.frame.number_rates.2,← t]
  refine Eq.mp (congrArg Positive ?_) e
  -- The two transposed entries are stated explicitly for Lean 4.36.
  funext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · exact gram_flip r (ind u.G) (number u.M)
  · rfl
  · rfl
  · exact gram_flip r (nested (r-1) u.H) (number u.M)
  · rfl
  · rfl

theorem Admissible.frequency_eq (h : Admissible u z) (i : Fin 2) :
    frequency m r i = mean r (mask u.M i.val) := by
  fin_cases i
  · exact h.frame.mask_rates.1.symm
  exact h.frame.mask_rates.2.symm

theorem Admissible.countProj_eq (h : Admissible u z) (i : Fin 2) :
    countProj n m r i = cov r (mask u.M i.val) (number u.M) := by
  rw [countProj,h.frequency_eq,mask_count,h.frame.number_rates.1]

theorem Admissible.countCov_eq (h : Admissible u z) (i j : Fin 2) :
    countCov m r i j = cov r (mask u.M i.val) (mask u.M j.val) := by
  rw [countCov,mask_product,h.frequency_eq,h.frequency_eq]

theorem Admissible.countFirst_eq (h : Admissible u z) (i j : Fin 2) :
    countFirst n m r i j = linearGram r (mask u.M i.val) (mask u.M j.val) := by
  rw [countFirst,h.countProj_eq j, h.frame.mask_proj,h.frame.number_rates.1,
    h.frame.number_rates.2,countVar,countProj,h.frequency_eq]

theorem Admissible.projCross (h : Admissible u z) (i j : Fin 2) :
    u.book.projCross i j = linearGram r (mask u.M i.val) (active r u.G u.H j) := by
  rw [Book.projCross,h.projBase,h.frame.mask_proj,h.frame.number_rates.1,
    h.frame.number_rates.2,countVar,countProj,h.frequency_eq]

theorem Admissible.mask_active (h : Admissible u z) (i j : Fin 2) :
    u.book.bin (baseKind j) i.val 0 (.raw []) =
      block r i.val u.M (active r u.G u.H j) u.T := by
  rw [read_bin,← zone_fixed h.frame.order.disjoint h.frame.all
    (show i.val ≤ min r u.M.card by
      have a := h.frame.hr
      have b := h.frame.hm
      rw [h.frame.size]; omega)
    (show r ≤ u.T.card by have a := h.frame.room; omega)]
  have l : (baseKind j).lower = false := by fin_cases j <;> rfl
  rw [← row_active u j]
  refine avg_congr fun X hx => ?_
  simp only [Tag.rank,Tag.choose,l,Bool.false_eq_true,↓reduceIte,pow_zero,one_mul,
    Sample.expr,avg_mul_left,← row_avg _ _ _ hx]

theorem Admissible.covCross (h : Admissible u z) (i j : Fin 2) :
    u.book.covCross i j = cov r (mask u.M i.val) (active r u.G u.H j) := by
  rw [Book.covCross,h.frequency_eq,h.mask_active,row_mean,row_active,h.frame.mask_cov (by omega)]

end Erdos1020.Slice.Traces.Moments
end
end FileRuleCount

/- Erdos1020General/RuleTally.lean -/
section FileRuleTally
/-! Disjoint averages of count indicators and the two underlying fields. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def countField (n m r : ℕ) (i j : Fin 2) :=
  if i = 0 ∧ j = 0 then
    failure (m+1) r * (diffRate n m r + (1-xParam m*(1/(r:ℝ)))*lowerFail m r)
  else if i = 1 ∧ j = 1 then lowerFail (m+1) r*diffRate n m r/(1-1/(r:ℝ))
  else lowerFail (m+1) r * diffRate n m r

def Book.fieldCross (v : Book n m r) (i j : Fin 2) :=
  let U := frequency m r i*(v.bin .p i.val 0 (.field .U [])-v.offset)
  let J := frequency m r i*v.bin .p i.val 0 (.field .J [])
  if j = 0 then (lowWeight (m+1) r*U-lowWeight m r*J)/upWeight m r else J

theorem Admissible.countField_eq (h : Admissible u z) (i j : Fin 2) :
    countField n m r i j = ip r (D r (mask u.M i.val)) (mask u.M j.val) := by
  have t := h.frame.hr
  fin_cases i <;> fin_cases j
  · exact h.frame.mask_D00.symm
  · exact h.frame.mask_D01.symm
  · rw [D_symmetric (by omega) h.frame.within]
    exact h.frame.mask_D01.symm
  exact h.frame.mask_D11.symm

theorem Admissible.mask_field (h : Admissible u z) (i : Fin 2) (b : Charge) :
    u.book.bin .p i.val 0 (.field b []) =
      block r i.val u.M (b.value m r u.G u.H) u.T := by
  rw [read_bin,← zone_fixed h.frame.order.disjoint h.frame.all
    (show i.val ≤ min r u.M.card by
      have a := h.frame.hr
      have c := h.frame.hm
      rw [h.frame.size]; omega)
    (show r ≤ u.T.card by have a := h.frame.room; omega),← JointAvg.upper]
  simp only [Tag.value,Tag.rank,Tag.choose,Tag.lower,Sample.expr,monomial,List.map_nil,
    List.prod_nil,pow_zero,mul_one,one_mul,Bool.false_eq_true,↓reduceIte]

theorem Admissible.fieldCross (h : Admissible u z) (i j : Fin 2) :
    u.book.fieldCross i j = ip r (D r (mask u.M i.val)) (active r u.G u.H j) := by
  have t := h.frame.hr
  rw [Book.fieldCross,h.frequency_eq,h.mask_field,h.mask_field,h.read_offset,
    D_symmetric (by omega) h.frame.within]
  fin_cases j
  · exact (h.frame.upper_field (by omega : i.val ≤ 1) u.G u.H).symm
  exact (h.frame.lower_field (by omega : i.val ≤ 1) u.H).symm

def fourByFour (a b c : Array2 2) : Array2 4 :=
  ![![a 0 0,a 0 1,b 0 0,b 1 0],![a 1 0,a 1 1,b 0 1,b 1 1],
    ![b 0 0,b 0 1,c 0 0,c 0 1],![b 1 0,b 1 1,c 1 0,c 1 1]]

def Book.anchorR (v : Book n m r) :=
  fourByFour v.baseR (fun i j => v.covCross i j - v.projCross i j)
    (fun i j => countCov m r i j - countFirst n m r i j)

def Book.anchorW (v : Book n m r) :=
  fourByFour v.baseW (fun i j => v.fieldCross i j - v.projCross i j)
    (fun i j => countField n m r i j - countFirst n m r i j)

theorem cov_swap (r : ℕ) (f g : Row n → ℝ) : cov r f g = cov r g f := by
  rw [cov,cov,mul_comm,ip,ip,comm]

theorem Admissible.anchorR (h : Admissible u z) :
    u.book.anchorR = newVar r (counted u.M r u.G u.H) 1 (liftedVar m r u.H) := by
  simp only [Book.anchorR,h.baseR,fourByFour,h.covCross,h.projCross,h.countCov_eq,h.countFirst_eq]
  -- Handle the transposed submatrix before any definitional reduction.
  funext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  rotate_left 2
  · rfl
  · rfl
  rotate_left 2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  all_goals
    simp only [newVar]
    exact congrArg₂ (· - ·) (cov_swap _ _ _) (gram_flip _ _ _)

theorem Admissible.anchorW (h : Admissible u z) :
    u.book.anchorW = W r (counted u.M r u.G u.H) := by
  have t := h.frame.hr
  simp only [Book.anchorW,h.baseW,fourByFour,h.fieldCross,h.projCross,h.countField_eq,h.countFirst_eq]
  -- Handle the transposed submatrix before any definitional reduction.
  funext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  rotate_left 2
  · rfl
  · rfl
  rotate_left 2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  all_goals
    exact congrArg₂ (· - ·) (D_symmetric (by omega : 2 ≤ r) h.frame.within _ _) (gram_flip _ _ _)

def Book.anchorPanel (v : Book n m r) : Panel :=
  ⟨[],v.countMatrix :: spectrum n r v.anchorR v.anchorW⟩

theorem Admissible.anchorPanel (h : Admissible u z) : u.book.anchorPanel.holds := by
  refine ⟨(fun _ ha => by cases ha),?_⟩
  rw [Book.anchorPanel,List.forall_mem_cons,h.anchorR,h.anchorW]
  exact ⟨h.countMatrix,spectrum_pos (MatrixBand.two (h.frame.anchor_band h.line.toPair))⟩

theorem anchorFits (v : Book n m r) : v.anchorPanel.fits 0 [3,4,4] := ⟨rfl,rfl⟩

def anchorRows (n m r : ℕ) (_z : Region) (v : Book n m r) := v.anchorPanel.rows []

end Erdos1020.Slice.Traces.Moments
end
end FileRuleTally

/- Erdos1020General/RuleMarkedProducts.lean -/
section FileRuleMarkedProducts
/-! Nonnegative multipliers for the last marked matrices and variance bounds. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def weights7 (z : Region) :=
  let C := topCap n m r z
  [v.q,C-v.q,v.q-v.meanTail,v.cut-v.meanTail,v.sep-v.cut,v.linkCap true-v.cut,
   v.va,v.quad C,v.mark 2/markScale n m r-v.q^2,v.pi-baseRate (wideSplit (m+1)) z,highRate (wideSplit (m+1)) z-v.pi,
   v.z0,v.z1,v.z0-v.z1,v.e-eLo (m+1) r z,eHi (m+1) r z-v.e,
   v.energy-vLo (m+1) r z,vHi (m+1) r z-v.energy]

def weights6 (z : Region) :=
  [(v.e-eLo (m+1) r z)*(eHi (m+1) r z-v.e),
   (v.energy-vLo (m+1) r z)*(vHi (m+1) r z-v.energy),1-v.z0,v.mark 2,v.vm,v.gain,1-v.gain]

def varianceList (z : Region) :=
  let C := topCap n m r z
  let V := vHi (m+1) r z
  [(V-v.va)*v.va,(V-v.va-markScale n m r*(1+Traces.ratio m r)*v.q^2)*v.va,
   ((C-v.q)*(v.q-v.sep))*v.va,(highRate (wideSplit (m+1)) z-v.pi)*v.va,(v.pi-baseRate (wideSplit (m+1)) z)*v.va,
   v.quad C*v.va,(C-v.q)*v.vm,v.q*v.vm]

end Book

theorem Admissible.nonneg_mark (h : Admissible u z) : 0 ≤ u.book.mark 2 := by
  rw [read_mark]
  exact mul_nonneg h.frame.kap_pos.le (sum_nonneg fun i _ => sq_nonneg _)

theorem Admissible.mark_ratio (h : Admissible u z) :
    0 ≤ u.book.mark 2 / markScale n m r - u.book.q^2 := by
  rw [sub_nonneg,le_div_iff₀ h.scale_pos,mul_comm]
  exact sub_nonneg.mp h.split.1

theorem Admissible.weights7 (h : Admissible u z) (hz : marked z = true) :
    ∀ x ∈ u.book.weights7 z, 0 ≤ x := by
  obtain ⟨a,_,b,c,d,_⟩ := h.ordering
  obtain ⟨l,w⟩ := h.interval hz
  obtain ⟨e,f,g,k⟩ := h.bounds
  simp only [Book.weights7,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨a,sub_nonneg.mpr h.q_le,sub_nonneg.mpr ((b.trans c).trans d),
    sub_nonneg.mpr b,sub_nonneg.mpr c,sub_nonneg.mpr (h.linkCap true _ h.next.mem),
    h.split.2.1,h.quad h.upperCap,h.mark_ratio,sub_nonneg.mpr l,sub_nonneg.mpr w,
    h.rates.1.1,h.rates.2.1.1,sub_nonneg.mpr h.coupled.1,
    sub_nonneg.mpr e,sub_nonneg.mpr f,sub_nonneg.mpr g,sub_nonneg.mpr k,fun _ => trivial⟩

theorem Admissible.weights6 (h : Admissible u z) : ∀ x ∈ u.book.weights6 z, 0 ≤ x := by
  obtain ⟨e,f,g,k⟩ := h.bounds
  simp only [Book.weights6,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr f),
    mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr k),sub_nonneg.mpr h.rates.1.2,
    h.nonneg_mark,h.split.1,h.gain_range.1,sub_nonneg.mpr h.gain_range.2,fun _ => trivial⟩

theorem Admissible.varianceList (h : Admissible u z) (hz : marked z = true) :
    ∀ x ∈ u.book.varianceList z, 0 ≤ x := by
  obtain ⟨a,b,c⟩ := h.split
  have t := h.bounds.2.2.2
  obtain ⟨l,w⟩ := h.interval hz
  have p := mul_nonneg (mul_nonneg h.scale_pos.le
    (add_nonneg zero_le_one h.frame.ratio_bounds.1.le)) (sq_nonneg u.book.q)
  simp only [Book.varianceList,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨mul_nonneg (by linarith only [c,p,a,t]) b,mul_nonneg (by linarith only [c,a,t]) b,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h.q_le) (sub_nonneg.mpr h.ordering.2.2.2.2.1)) b,
    mul_nonneg (sub_nonneg.mpr w) b,mul_nonneg (sub_nonneg.mpr l) b,
    mul_nonneg (h.quad h.upperCap) b,mul_nonneg (sub_nonneg.mpr h.q_le) a,
    mul_nonneg h.ordering.1 a,fun _ => trivial⟩

end Erdos1020.Slice.Traces.Moments
end
end FileRuleMarkedProducts

/- Erdos1020General/RuleMarked.lean -/
section FileRuleMarked
/-! All 218 extra signs and 71 extra matrices in the three regions close to a star. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def weightedOuter {d : ℕ} (a : Fin d → ℝ) (xs : List ℝ) := xs.map ((outerSheet a).times ·)

theorem weightedOuter_pos {d : ℕ} (a : Fin d → ℝ) {xs : List ℝ} (h : ∀ x ∈ xs, 0 ≤ x) :
    ∀ A ∈ weightedOuter a xs, A.holds := by
  intro A hA
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hA
  exact (outerSheet_pos a).times (h x hx)

namespace Book
variable (v : Book n m r)

def top17 :=
  ![1,v.energy,v.q,v.mark 2,v.q^2,v.q*v.energy,v.e,v.q*v.e,v.e*v.energy,v.S 3,
    v.mark 3,v.S 4,v.mark 4,v.e^2,v.energy^2,v.z0,v.z1]

def both14 := ![1,v.e,v.energy,v.q,v.mark 2,v.q^2,v.va,v.cut,v.z0,v.z1,v.pi,v.sep,v.mark 3,v.S 3]

def markedOuter (z : Region) : Panel :=
  ⟨v.varianceList z,[outerSheet v.top17,outerSheet v.both14] ++
    weightedOuter ![1,v.q,v.energy,v.cut,v.z0,v.z1,v.e] (v.weights7 z) ++
    weightedOuter ![1,v.e,v.energy,v.q,v.z0,v.z1] (v.weights6 z)⟩

def tracePanel : Panel := ⟨v.traceScalars,v.traceTests⟩

def markedPanel (z : Region) : Panel :=
  ((((((((v.markPanel z).add (v.costs z)).add (v.refusals z)).add (v.linkPanel z)).add
    (v.orderPanel z)).add (v.spreadPanel z)).add v.anchorPanel).add v.tracePanel).add
      (v.markedOuter z)

end Book

theorem Admissible.markedOuter (h : Admissible u z) (hz : marked z = true) :
    (u.book.markedOuter z).holds := by
  refine ⟨h.varianceList hz,?_⟩
  simp only [Book.markedOuter,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨⟨⟨outerSheet_pos _,outerSheet_pos _,fun _ => trivial⟩,weightedOuter_pos _ (h.weights7 hz)⟩,
    weightedOuter_pos _ h.weights6⟩

theorem Admissible.tracePanel (h : Admissible u z) : u.book.tracePanel.holds :=
  ⟨h.traceScalars,h.traceTests⟩

theorem Admissible.markedPanel (h : Admissible u z) (hz : marked z = true) :
    (u.book.markedPanel z).holds :=
  (((((((h.markPanel.add (h.costs hz)).add h.refusals).add h.linkPanel).add
    h.orderPanel).add h.spreadPanel).add h.anchorPanel).add h.tracePanel).add (h.markedOuter hz)

theorem outerFits (v : Book n m r) (z : Region) :
    (v.markedOuter z).fits 8 [17,14,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6,6,6,6,6,6,6] :=
  ⟨rfl,rfl⟩

theorem traceFits (v : Book n m r) :
    v.tracePanel.fits 3 [14,7,18,8,14,14,7,18,8,14,14,18,14,14,7,18,8,14,14,18,14] :=
  ⟨rfl,rfl⟩

theorem markedFits (v : Book n m r) (z : Region) : (v.markedPanel z).fits 218 more :=
  ((((((((markFits v z).add (costFits v z)).add (refusalFits v z)).add (linkFits v z)).add
    (orderFits v z)).add (spreadFits v z)).add (anchorFits v)).add (traceFits v)).add (outerFits v z)

def outerRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.markedOuter z).rows []
def markedRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.markedPanel z).rows []

theorem markedCount (n m r : ℕ) (z : Region) (v : Book n m r) :
    (markedRows n m r z v).length = 3357 := by
  rw [markedRows,Panel.length (markedFits _ _)]
  decide +kernel

end Erdos1020.Slice.Traces.Moments
end
end FileRuleMarked

/- Erdos1020General/RuleAll.lean -/
section FileRuleAll
/-! All equations, scalar signs and positive semidefinite inequalities in the stored order. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

open Certificate

def Book.panel (v : Book n m r) (z : Region) :=
  if marked z then ((v.core z).add (v.markedPanel z)).add (v.margins z)
  else (v.core z).add (v.margins z)

def Book.rows (v : Book n m r) (z : Region) := (v.splice.panel z).rows v.splice.equalities

theorem panelFits (v : Book n m r) (z : Region) :
    (v.panel z).fits (singles (m+1) z) (common ++ if marked z then more else []) := by
  rw [Book.panel,singles]
  split
  · exact ((coreFits v z).add (markedFits v z)).add (margins_fit v z)
  exact (coreFits v z).add (margins_fit v z)

theorem extent_append (a b : List ℕ) :
    extent (a ++ b) = extent a + extent b := by
  induction a with
  | nil => simp [extent]
  | cons j a e => rw [List.cons_append,extent,extent,e,add_assoc]

theorem rowCount (v : Book n m r) (z : Region) :
    (v.rows z).length = height (m+1) z := by
  rw [Book.rows,Panel.length (panelFits _ _),eqs_length,Moments.rows,shapes,
    extent_append (List.replicate _ 1),extent_ones,add_assoc]

theorem Admissible.panel (h : Admissible u z) : (u.book.panel z).holds := by
  rw [Book.panel]
  split
  · exact (h.core.add (h.markedPanel ‹_›)).add h.margins
  exact h.core.add h.margins

theorem Admissible.feasible (h : Admissible u z)
    {w : Fin (height (m+1) z) → ℝ} (align : Align (readAt w) 0 (u.book.rows z)) :
    Feasible 6 (shapes (m+1) z) w := by
  rw [Book.rows,h.splice] at align
  exact Panel.feasible (panelFits u.book z) h.panel (eqs_length _) h.equalities align

def Formula (m r : ℕ) (z : Region) (a : ArrayAt m z) :=
  ∀ u : Setup ((m+1)*r-1) m r, Admissible u z →
    Align (readAt (scores a (assignment u z))) 0 (u.book.rows z)

theorem Formula.laws {a : ArrayAt m z} (h : Formula m r z a) : RowLaws m r z a :=
  fun u hu => hu.feasible (h u hu)

theorem Formula.signed {a : ArrayAt m z} (h : Formula m r z a) (d : SignData m r z a) :
    Signed z (m+1) r := ⟨a,h.laws,⟨d⟩⟩

theorem Formula.impossible {a : ArrayAt m z} (h : Formula m r z a) (d : SignData m r z a)
    {u : Setup ((m+1)*r-1) m r} (t : Admissible u z) : False :=
  d.refute h.laws t

end Erdos1020.Slice.Traces.Moments
end
end FileRuleAll

/- Erdos1020General/ReduceOrder.lean -/
section FileReduceOrder
/-! Sort the local powers, absorb zero exponents, and fix the order of the field pairs. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def positiveList : List ℕ → List ℕ
  | [] => []
  | 0 :: p => positiveList p
  | (a+1) :: p => (a+1) :: positiveList p

def zeroFactor (s : ℕ) : List ℕ → ℝ
  | [] => 1
  | 0 :: p => s * zeroFactor s p
  | (_+1) :: p => zeroFactor s p

/-- A transparent insertion step for the later kernel reductions. -/
def insertIndex (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertIndex a bs

def orderedList (p : List ℕ) := (positiveList p).foldr insertIndex []

theorem orderedList_eq (p : List ℕ) :
    orderedList p = (positiveList p).insertionSort (· ≤ ·) := by
  have step (a : ℕ) (l : List ℕ) : insertIndex a l = l.orderedInsert (· ≤ ·) a := by
    induction l with
    | nil => simp [insertIndex]
    | cons b l ih => simp [insertIndex, ih]
  unfold orderedList
  induction positiveList p with
  | nil => simp
  | cons a l ih => simp [ih, step]

theorem order_literal : orderedList [2,0,1,1,4,0] = [1,1,2,4] := rfl

theorem mono_positive (c : Fin n → ℝ) (p : List ℕ) (X : Row n) :
    monomial c p X = zeroFactor X.card p * monomial c (positiveList p) X := by
  induction p with
  | nil => simp [positiveList,zeroFactor]
  | cons a p ih =>
    cases a with
    | zero =>
      rw [mono_cons,zeroFactor,positiveList,ih,mul_assoc]
      simp [power]
    | succ a =>
      rw [mono_cons,zeroFactor,positiveList,mono_cons,ih,mul_left_comm]

theorem mono_ordered (c : Fin n → ℝ) (p : List ℕ) (X : Row n) :
    monomial c p X = zeroFactor X.card p * monomial c (orderedList p) X := by
  rw [mono_positive,orderedList_eq,mono_perm c (List.perm_insertionSort (· ≤ ·) (positiveList p)).symm]

def Sample.sort : Sample → Sample
  | .raw p => .raw (orderedList p)
  | .field t p => .field t (orderedList p)
  | .square .U .J => .square .J .U
  | .square b t => .square b t

def Sample.coeff (s : ℕ) : Sample → ℝ
  | .raw p | .field _ p => zeroFactor s p
  | .square _ _ => 1

theorem chosen_card (a : Tag) {X Y : Row n} (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) :
    (a.choose X Y).card = a.rank r := by
  unfold Tag.choose Tag.rank
  split
  · exact (mem_powersetCard.mp hy).2
  exact (mem_powersetCard.mp hx).2

theorem Sample.sort_eq (f : Sample) (u : Setup n m r) (a : Tag) {X Y : Row n}
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) :
    f.expr u a X Y = f.coeff (a.rank r) * f.sort.expr u a X Y := by
  cases f with
  | raw p => rw [expr,sort,expr,coeff,mono_ordered,chosen_card a hx hy]
  | field t p => rw [expr,sort,expr,coeff,mono_ordered,chosen_card a hx hy,mul_left_comm]
  | square b t => cases b <;> cases t <;> simp only [expr,sort,coeff,one_mul,mul_comm]

def Book.withKeys (v : Book n m r) (f : Key → ℝ) : Book n m r := ⟨f,v.kernel⟩

theorem Book.withKeys_eq (v : Book n m r) {f : Key → ℝ} (h : ∀ k, f k = v.get k) :
    v.withKeys f = v := by rw [withKeys,funext h]

def Book.sortKey (v : Book n m r) : Key → ℝ
  | .moment a f => f.coeff (a.rank r)*v.get (.moment a f.sort)
  | .bin a d j f => f.coeff (a.rank r)*v.bin a d j f.sort
  | k => v.get k

def Book.sorted (v : Book n m r) := v.withKeys v.sortKey

theorem sorted_eq (u : Setup n m r) : u.book.sorted = u.book := by
  refine Book.withKeys_eq _ fun k => ?_
  cases k <;> try rfl
  · rename_i a f
    rw [Book.sortKey,read_sample,read_sample,← JointAvg.scale]
    refine JointAvg.congr fun X hx Y hy => ?_
    rw [f.sort_eq u a hx hy,mul_left_comm]
  rename_i a d j f
  change _ = u.book.bin a d j f
  rw [Book.sortKey,read_bin,read_bin,← JointAvg.scale]
  refine JointAvg.congr fun X hx Y hy => ?_
  rw [f.sort_eq u a hx hy]
  ring

end Erdos1020.Slice.Traces.Moments
end
end FileReduceOrder
