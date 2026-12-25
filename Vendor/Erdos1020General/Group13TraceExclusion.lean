module

public import Vendor.Erdos1020General.Group12TraceCost

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/TraceExclusion.lean -/
section FileTraceExclusion
/-! The exact averaged selector exclusion inequality on an arbitrary
set of named roles and an arbitrary remaining ordinary population. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q k t d : ℕ} {G L : Family n} {M T : Row n}
  {c : Fin k ↪ Fin n} {e : Fin q ↪ Fin n}

def accepts (M : Row n) (G : Family n) (X : Row n) :=
  M.filter (fun i => insert i X ∈ G)

def response (q k j a : ℕ) : ℝ :=
  if a = k then 0 else ((q-j).choose a:ℝ) / q.choose a

def exclude (q : ℕ) (M : Row n) (G : Family n) (X : Row n) :=
  response q M.card X.card (accepts M G X).card

theorem avg_price (hk : 2 ≤ k) (ht : 2 ≤ d+1) (pop : q = k*(d+1)-1)
    {A : Selector.Roles q k} (a : Selector.AverageBound q k d A) :
    lowWeight k (d+1) ≤ Score k (d+1)
      (mean (d+1) (fun X => (Selector.miss A false X : ℝ)))
      (mean d (fun X => (Selector.miss A true X : ℝ))) := by
  have pos := add_pos_of_nonneg_of_pos (target_nonneg k (d+1)) (failure_pos hk ht)
  have size := (ChordCut.room hk ht pop).trans (Nat.sub_le _ _)
  have u : (0:ℝ) < q.choose (d+1) := by exact_mod_cast Nat.choose_pos size
  have v : (0:ℝ) < q.choose d := by exact_mod_cast Nat.choose_pos (show d ≤ q by omega)
  unfold Selector.AverageBound at a
  have b := (Rat.cast_le (K := ℝ)).mpr a
  push_cast at b
  rw [Score,mean_sum,mean_sum,up_eq hk ht,lowWeight]
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_add, ← mul_assoc, ← mul_assoc _ (_ / (target _ _ + failure _ _)),
    mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']
  unfold target failure
  rw [← pop,Nat.add_sub_cancel]
  field_simp
  linarith only [b]

theorem good_map (im : univ.map c = M) (b : Bool) (X : Row q) :
    (Selector.good (roles c e G L) b X).map c =
      accepts M (if b then L else G) (X.map e) := by
  classical
  rw [← im]
  ext i
  simp only [Selector.good,accepts,mem_filter,mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨j,h,rfl⟩
    refine ⟨⟨j,rfl⟩,?_⟩
    cases b <;> simpa [rowAt] using h
  rintro ⟨⟨j,rfl⟩,h⟩
  refine ⟨j,?_,rfl⟩
  cases b <;> simpa [rowAt] using h

theorem mean_miss (im : univ.map c = M) (em : univ.map e = T)
    (G L : Family n) (b : Bool) (s : ℕ) :
    mean s (fun X => (Selector.miss (roles c e G L) b X : ℝ)) =
      avg (layer s T) (exclude q M (if b then L else G)) := by
  have size : M.card = k := by rw [← im,card_map,card_univ,Fintype.card_fin]
  rw [← mean_pull em]
  refine avg_congr fun X _ => ?_
  dsimp only [pull,exclude,response,Selector.miss]
  rw [size,← good_map im,card_map,card_map]
  split <;> push_cast <;> rfl

theorem selector (hk : 2 ≤ k) (ht : 2 ≤ t) (pop : T.card = k*t-1)
    (sz : M.card = k) (sep : Disjoint M T)
    (ls : LSStatement k t) (ins : Twin.Completes G L)
    (safe : ∀ Y ∈ L, Y ⊆ M ∪ T →
      ¬ (G.filter fun X => Disjoint X Y ∧ X ⊆ M ∪ T).HasHypergraphMatching (k-1)) :
    lowWeight k t ≤ Score k t
      (avg (layer t T) (exclude T.card M G)) (avg (layer (t-1) T) (exclude T.card M L)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  let c := (M.orderEmbOfFin sz).toEmbedding
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map c = M := map_orderEmbOfFin_univ _ _
  have em : univ.map e = T := map_orderEmbOfFin_univ _ _
  have s : Separate c e := fun i j eq =>
    disjoint_left.mp sep (image_mem im i) (eq.symm ▸ image_mem em j)
  have h : Safe c e G L := by
    unfold Safe territory
    rw [im,em]
    exact safe
  have room : k ≤ T.card := by have := Nat.mul_le_mul_left k ht; omega
  have add : T.card+1 = k*(d+1) := by
    rw [pop]
    exact Nat.sub_add_cancel (by omega : 1 ≤ k*d.succ)
  have a := Selector.average (by omega : 1 ≤ k) pop room ls
    (s.cross h add) (s.inserts ins)
  have b := avg_price hk ht pop a
  rw [mean_miss im em,mean_miss im em] at b
  exact b

end Erdos1020.Slice.Traces
end
end FileTraceExclusion

/- Erdos1020General/TracePascal.lean -/
section FileTracePascal
/-! Convexity of the hypergeometric probability as a function of the
number of accepted marks, up to the last nonzero value. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {q k j m a : ℕ}

theorem secant {g : ℕ → ℝ} (slope : ∀ i j, i ≤ j → g (i+1)-g i ≤ g (j+1)-g j)
    (h : a ≤ m) : (m:ℝ)*(g a - g 0) ≤ a*(g m - g 0) := by
  induction m,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have u : g a - g 0 ≤ a*(g (b+1)-g b) := by
      have t := sum_le_sum (s := range a) fun i hi =>
        slope i b ((mem_range.mp hi).le.trans hb)
      rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul] at t
      exact t
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih,u]

theorem pascal (h : a ≤ m) (room : m ≤ q) (j : ℕ) :
    (m:ℝ)*((q-a).choose j:ℝ) ≤
      (m-a:ℝ)*q.choose j + (a:ℝ)*(q-m).choose j := by
  let g := fun i : ℕ => ((q-m+i).choose j:ℝ)
  have slope : ∀ i l, i ≤ l → g (i+1)-g i ≤ g (l+1)-g l := by
    intro i l il
    unfold g
    cases j with
    | zero => simp
    | succ j =>
      rw [← Nat.add_assoc,← Nat.add_assoc,Nat.choose_succ_succ,Nat.choose_succ_succ
        (q-m+l) j,Nat.cast_add,Nat.cast_add,add_sub_cancel_right,add_sub_cancel_right]
      exact_mod_cast Nat.choose_le_choose j (Nat.add_le_add_left il _)
  have t := secant slope (Nat.sub_le m a)
  unfold g at t
  rw [Nat.sub_add_cancel room,Nat.add_zero,show q-m+(m-a)=q-a by omega,
    Nat.cast_sub h] at t
  linarith only [t]

def endpoint (q j m : ℕ) := ((q-m).choose j:ℝ)/q.choose j

theorem response_eq (ha : a < k) (room : a+j ≤ q) :
    response q k j a = endpoint q j a := by
  rw [response,ite_eq_right ha.ne,endpoint,← inv_inj,inv_div,inv_div]
  exact (Weights.exchange room).symm

theorem response_bounds (a k j q : ℕ) :
    0 ≤ response q k j a ∧ response q k j a ≤ 1 := by
  rw [response]
  split
  · norm_num
  have t : ((q-j).choose a:ℝ) ≤ q.choose a := by
    exact_mod_cast Nat.choose_le_choose a (Nat.sub_le q j)
  exact ⟨by positivity,div_le_one_of_le₀ t (by positivity)⟩

theorem response_line (ha : a ≤ m) (room : m+j ≤ q) (lt : m < k) :
    (m:ℝ)*response q k j a ≤ m-a+(a:ℝ)*endpoint q j m := by
  have pos : (0:ℝ) < q.choose j := by exact_mod_cast Nat.choose_pos (show j ≤ q by omega)
  rw [response_eq (ha.trans_lt lt) (by omega),endpoint,endpoint]
  field_simp
  linarith only [pascal ha (by omega : m ≤ q) j]

theorem endpoint_lower (hk : 2 ≤ k) (ht : 2 ≤ j) :
    endpoint (k*j-1) (j-1) (k-1) = lowerFail k j := by rw [lower_eq hk ht,endpoint]

end Erdos1020.Slice.Traces
end
end FileTracePascal

/- Erdos1020General/TraceDiscount.lean -/
section FileTraceDiscount
/-! A selected exterior role saves the whole baseline miss cost.
Otherwise failures among the earlier roles pay at the secant price. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q m s : ℕ} {M T X : Row n} {G : Family n} {f : Row n → ℝ} {i : Fin n}

def failed (M : Row n) (f : Row n → ℝ) (X : Row n) :=
  avg M fun j => 1-f (insert j X)

theorem failed_range (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (M X : Row n) :
    0 ≤ failed M f X ∧ failed M f X ≤ 1 :=
  avg_range fun _ _ => ⟨sub_nonneg.mpr (h _).2,sub_le_self _ (h _).1⟩

theorem single_mean (M T : Row n) (s : ℕ) (f : Row n → ℝ) :
    single s M f T = avg (layer (s-1) T) (failed M f) := by
  unfold single block
  rw [avg_swap]
  refine avg_congr fun X _ => ?_
  rw [layer,powersetCard_one,K5M2.avg_map]
  simp [failed]

theorem failed_ind (hm : 1 ≤ M.card) (G : Family n) (X : Row n) :
    failed M (ind G) X = 1-((accepts M G X).card:ℝ)/M.card := by
  rw [failed,avg_sub,avg_const (card_pos.mp hm)]
  simp only [avg,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one,accepts]

theorem discount (hm : 1 ≤ M.card) (room : M.card+X.card ≤ q) (hi : i ∉ M)
    (all : insert i X ∈ G → ∀ j ∈ M, insert j X ∈ G) :
    exclude q (insert i M) G X + endpoint q X.card M.card * ind G (insert i X) ≤
      endpoint q X.card M.card + (1-endpoint q X.card M.card)*failed M (ind G) X := by
  rw [exclude,card_insert_of_notMem hi]
  by_cases hit : insert i X ∈ G
  · have eq : accepts (insert i M) G X = insert i M := by
      exact filter_true_of_mem fun j hj => by
        rcases mem_insert.mp hj with rfl | inM
        · exact hit
        exact all hit j inM
    have e : accepts M G X = M := filter_true_of_mem (all hit)
    have pos : 0 < (M.card:ℝ) := by exact_mod_cast (show 0 < M.card by omega)
    rw [eq,card_insert_of_notMem hi,response,ite_eq_left rfl,failed_ind hm,e,div_self pos.ne']
    simp [ind,hit]
  have eq : accepts (insert i M) G X = accepts M G X := by simp [accepts,filter_insert,hit]
  have le : (accepts M G X).card ≤ M.card := card_filter_le _ _
  have g := response_line le room (Nat.lt_succ_self _)
  have pos : 0 < (M.card:ℝ) := by exact_mod_cast (show 0 < M.card by omega)
  rw [eq,failed_ind hm,ind,ite_eq_right hit]
  field_simp
  linarith only [g]

theorem mean_discount (hm : 1 ≤ M.card) (room : M.card+(s-1) ≤ (T.erase i).card)
    (ord : Earlier M T) (hi : i ∈ T) (dec : Decreasing (ind G)) :
    let b := endpoint (T.erase i).card (s-1) M.card
    avg (layer (s-1) (T.erase i)) (exclude (T.erase i).card (insert i M) G) +
      b*link s (ind G) T i ≤ b + (1-b)*single s M (ind G) (T.erase i) := by
  have ne := powersetCard_nonempty.mpr (show s-1 ≤ (T.erase i).card by omega)
  have off : i ∉ M := disjoint_right.mp ord.disjoint hi
  dsimp only
  rw [single_mean,link,← avg_mul_left,← avg_mul_left,← avg_add]
  refine le_trans (b := avg (layer (s-1) (T.erase i)) (fun X =>
    endpoint (T.erase i).card (s-1) M.card +
      (1-endpoint (T.erase i).card (s-1) M.card)*failed M (ind G) X)) ?_
    (by rw [avg_add,avg_const ne])
  refine avg_mono fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have ok : insert i X ∈ G → ∀ j ∈ M, insert j X ∈ G := by
    intro hit j hj
    have ji := ord j hj i hi
    have x : i ∉ X := fun a => notMem_erase i T (sub a)
    have z : j ∉ X := fun a => disjoint_left.mp ord.disjoint hj (mem_of_mem_erase (sub a))
    by_contra miss
    have e := dec.compare ji z x
    norm_num [ind,hit,miss] at e
  simpa only [sz] using discount hm (by omega : M.card+X.card ≤ (T.erase i).card) off ok

end Erdos1020.Slice.Traces
end
end FileTraceDiscount

/- Erdos1020General/TraceSelected.lean -/
section FileTraceSelected
/-! The two-layer chord on removing the marks and one exterior point.
The positive support of the lower layer suffices. Increasing that
layer raises the link and only decreases the failure charge. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n k t m r : ℕ} {M T : Row n} {G L : Family n} {H : Row n → ℝ} {i : Fin n}

theorem completes_support (sub : L ⊆ Twin.eligible k r G) : Twin.Completes G L := by
  classical
  exact fun _ h => (mem_filter.mp (sub h)).2.1

theorem dec_support (h : Decreasing H) : Decreasing (ind (Positives H)) := by
  apply decreasing_ind
  intro i j ij X hx hj hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 (h X _ _ ij hj hi)⟩

theorem unprice (hk : 2 ≤ k) (ht : 2 ≤ t) {u v : ℝ} (h : lowWeight k t ≤ Score k t u v) :
    1 ≤ price k t * u + v := by
  apply le_of_mul_le_mul_left _ (low_pos hk ht)
  rw [mul_one,mul_add,← mul_assoc,price,mul_div_cancel₀ _ (low_pos hk ht).ne']
  exact h

theorem penalty_eq (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (1-lowerFail k t)*penalty k t = price k t*(1-failure k t) := by
  rw [← price_eq hk ht,penalty,mul_assoc,mul_div_cancel₀ _ (failure_pos hk ht).ne']

theorem selector_price (hk : 2 ≤ k) (ht : 2 ≤ t) {u v x y a b : ℝ}
    (h : lowWeight k t ≤ Score k t u v)
    (hu : u + failure k t*x ≤ failure k t+(1-failure k t)*a)
    (hv : v + lowerFail k t*y ≤ lowerFail k t+(1-lowerFail k t)*b) :
    (1-lowerFail k t)*x + lowerFail k t*y ≤
      (1-lowerFail k t)*(penalty k t*a + b) := by
  rw [mul_add (1-lowerFail k t),← mul_assoc,penalty_eq hk ht]
  linarith only [unprice hk ht h,hv,mul_le_mul_of_nonneg_left hu (price_pos hk ht).le,
    price_eq hk ht,congrArg (· * x) (price_eq hk ht)]

theorem Frame.select_at (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement (m+1) (r-1)) (hi : i ∈ T) :
    lowWeight (m+1) (r-1) ≤ Score (m+1) (r-1)
      (avg (layer (r-1) (T.erase i)) (exclude (T.erase i).card (insert i M) G))
      (avg (layer (r-1-1) (T.erase i)) (exclude (T.erase i).card (insert i M) (Positives H))) := by
  have t := p.hr
  have k := p.hm
  have sep := p.order.disjoint
  refine selector (by omega) (by omega) (by rw [card_erase_of_mem hi,p.pop])
    (by rw [card_insert_of_notMem (disjoint_right.mp sep hi),p.size])
    (disjoint_insert_left.mpr ⟨notMem_erase i T,sep.mono_right (erase_subset _ _)⟩)
    ls (completes_support o.pos_sub) ?_
  classical
  rintro Y hy _ ⟨A,sub,sz,dis⟩
  apply (mem_filter.mp (o.pos_sub hy)).2.2
  refine ⟨A,fun X hx => ?_,sz,dis⟩
  have z := mem_filter.mp (sub hx)
  exact mem_filter.mpr ⟨z.1,z.2.1⟩

theorem Frame.selected (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement (m+1) (r-1)) : SelectedLinks m r M T G H := by
  intro i hi
  have a := p.hm
  have h := p.hr
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have sz : (T.erase i).card = (m+1)*(r-1)-1 := by rw [card_erase_of_mem hi,p.pop]
  have z : M.card+(r-1) ≤ (T.erase i).card := by
    rw [sz,p.size,Nat.succ_mul]
    have := Nat.mul_le_mul_left m t
    omega
  have hm : 1 ≤ M.card := by rw [p.size]; omega
  have u := mean_discount hm z p.order hi (decreasing_ind o.shifted)
  have v := mean_discount hm (by omega : M.card+(r-1-1) ≤ (T.erase i).card)
    p.order hi (dec_support o.dec)
  have e0 : endpoint (T.erase i).card (r-1) M.card = failure (m+1) (r-1) := by
    rw [sz,p.size,failure,Nat.add_sub_cancel,endpoint]
  have e1 : endpoint (T.erase i).card (r-1-1) M.card = lowerFail (m+1) (r-1) := by
    rw [sz,p.size,← endpoint_lower k t,Nat.add_sub_cancel]
  dsimp only at u v
  rw [e0] at u
  rw [e1] at v
  have g : link (r-1) H T i ≤ link (r-1) (ind (Positives H)) T i :=
    avg_mono fun Y _ => o.dom _
  have f : single (r-1) M (ind (Positives H)) (T.erase i) ≤ single (r-1) M H (T.erase i) :=
    avg_mono fun J _ => avg_mono fun Y _ => sub_le_sub_left (o.dom _) 1
  apply selector_price k t (p.select_at o ls hi) u
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left g (lower_pos k t).le) _)
    (v.trans (add_le_add_right (mul_le_mul_of_nonneg_left f
      (sub_nonneg.mpr (lower_lt k t).le)) _))

end Erdos1020.Slice.Traces
end
end FileTraceSelected

/- Erdos1020General/TraceClose.lean -/
section FileTraceClose
/-! Large matching sizes in the exterior gap use just two of the
three available smaller chords. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

theorem Frame.exterior_gap (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) (hm : 15 ≤ m)
    (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1)) :
    1/25 < mass m r G H T ∧ (5 ≤ r → 1/20 < mass m r G H T) :=
  p.gap o hit ls hm (p.links o hm (p.selected o.toPair lt))

theorem exterior_large (hm : 15 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (o : Obstruction (m+1) r G H) (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1)) :
    3/100 < exteriorAverage (m+1) r G H ∧
      1/(2*((m:ℝ)+1)) < exteriorAverage (m+1) r G H := by
  have p := initial (by omega) hr pop
  exact large_window hm hr pop o ls (p.links o.toOnLine hm (p.selected o.toPair lt))

def SmallExterior : Prop :=
  ∀ m r : ℕ, 3 ≤ m → m ≤ 14 → 3 ≤ r → LSStatement m (r-1) →
    ∀ (G : Family ((m+1)*r-1)) (H : Row ((m+1)*r-1) → ℝ), Obstruction (m+1) r G H →
      3/100 ≤ exteriorAverage (m+1) r G H

theorem exterior_of_small (e : SmallExterior) : ExteriorInput := by
  intro m r hm hr s G H o
  have g := s (by omega)
  rcases le_or_gt m 14 with h | h
  · exact e m r hm h hr g.2.2 G H o
  exact (exterior_large h hr rfl o g.1 g.2.1).1.le

theorem windows_of_small (e : SmallExterior) : BoundsInput :=
  window_of_exterior (exterior_of_small e)

end Erdos1020.Slice.Traces
end
end FileTraceClose

/- Erdos1020General/LayerFirst.lean -/
section FileLayerFirst
/-! A one-square proof of the degree-one bound for the selector.
The two inputs u and v have been rescaled so that disjoint averaging
uses their common weighted mean. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n : ℕ} {a b c u v w : ℝ}

def blend (b x y : ℝ) := (1-b)*x+b*y

def damp (m : ℕ) : ℝ := if m = 2 then 5/16 else 1/2

def allowance (m : ℕ) : ℝ := if m = 2 then 13/16 else if m = 3 then 1 else 3/4

theorem damp_pos (m : ℕ) : 0 < damp m := by
  unfold damp
  split <;> norm_num

theorem damp_eq (hm : 3 ≤ m) : damp m = 1/2 := ite_eq_right (by omega)

theorem allowance_eq (hm : 3 ≤ m) : allowance m = if m = 3 then 1 else 3/4 :=
  ite_eq_right (by omega)

structure Size (m t n : ℕ) : Prop where
  hm : 2 ≤ m
  ht : 2 ≤ t
  pop : n = (m+1)*t

theorem blend_mono {x y z p : ℝ} (hb : 0 ≤ b) (bb : b ≤ 1) (h : x ≤ z) (g : y ≤ p) :
    blend b x y ≤ blend b z p :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr bb))
    (mul_le_mul_of_nonneg_left g hb)

theorem blend_nn {x y : ℝ} (hb : 0 ≤ b) (bb : b ≤ 1) (h : 0 ≤ x) (g : 0 ≤ y) :
    0 ≤ blend b x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr bb) h) (mul_nonneg hb g)

theorem weighted_sq (a0 : 0 ≤ a) (a1 : a ≤ 2/3) (b0 : 0 ≤ b)
    (ab : a+b=1) (u v : ℝ) :
    a*(a*u+b*v)^2 ≤ 7/12*a*u^2+b*v^2 := by
  have cap : a*(12/7*a+b) ≤ 62/63 := by
    linarith only [mul_nonneg (sub_nonneg.mpr a1)
      (by positivity : 0 ≤ 5/7*a+31/21),congrArg (· * a) ab]
  have z : 0 ≤ 7/12*a*u^2+b*v^2 := by positivity
  have e : (a*u+b*v)^2 ≤ (12/7*a+b)*(7/12*a*u^2+b*v^2) := by
    linarith only [mul_nonneg (mul_nonneg a0 b0) (sq_nonneg (7*u-12*v))]
  linarith only [mul_le_mul_of_nonneg_left e a0,mul_le_mul_of_nonneg_right cap z,z]

theorem first_costs (hm : 3 ≤ m) (w0 : 0 ≤ w) (cap : w ≤ if m = 3 then 4/5 else 5/7) :
    1/(4*(1+w))+7/12*w ≤ allowance m ^ 2 ∧
    1/4+w ≤ allowance m ^ 2*(1+w) := by
  have pos : 0 < 4*(1+w) := by positivity
  rw [allowance_eq hm]
  split_ifs at cap ⊢
  · constructor
    · rw [← le_sub_iff_add_le,div_le_iff₀ pos]
      linarith only [w0,mul_le_mul_of_nonneg_right cap w0,cap]
    linarith
  constructor
  · rw [← le_sub_iff_add_le,div_le_iff₀ pos]
    linarith only [mul_nonneg (sub_nonneg.mpr cap) (by positivity : 0 ≤ 28*w+21)]
  linarith

theorem first_identity (w0 : 0 ≤ w) (b u v : ℝ) :
    blend b ((1+w)*(blend b u v - u/(2*(1+w)))^2) ((blend b u v - v/2)^2) =
      (1-b)*u^2/(4*(1+w))+b*v^2/4+(1-b)*w*(blend b u v)^2 := by
  unfold blend
  field_simp
  ring

theorem first (hm : 3 ≤ m) (hb : 1/3 ≤ b) (bb : b ≤ 1) (w0 : 0 ≤ w)
    (cap : w ≤ if m = 3 then 4/5 else 5/7) (hc : 1+w ≤ c) (u v : ℝ) :
    blend b ((1+w)*(blend b u v - u/(2*(1+w)))^2) ((blend b u v - v/2)^2) ≤
      allowance m^2 * blend b (u^2) (c*v^2) := by
  have b0 : 0 ≤ b := by linarith
  have a0 := sub_nonneg.mpr bb
  have h := weighted_sq a0 (by linarith : 1-b ≤ 2/3) b0 (by ring) u v
  obtain ⟨x,y⟩ := first_costs hm w0 cap
  have z := y.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  rw [first_identity w0]
  unfold blend
  rw [div_eq_mul_inv _ (4*(1+w))] at x ⊢
  linarith only [mul_le_mul_of_nonneg_left h w0,
    mul_le_mul_of_nonneg_right x (mul_nonneg a0 (sq_nonneg u)),
    mul_le_mul_of_nonneg_right z (mul_nonneg b0 (sq_nonneg v))]

end Erdos1020.Slice.TwoLayer
end
end FileLayerFirst

/- Erdos1020General/LayerShape.lean -/
section FileLayerShape
/-! Scale factors between the three layers t+1, t and t-1. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n : ℕ}

def shift (m t : ℕ) := ((m:ℝ)+1)/(m*t-1)
def lower (m t : ℕ) := ((m:ℝ)*t+1)/(m*(t-1))
def step (m t : ℕ) := (m:ℝ)*t/(m*t-1)
def trim (t : ℕ) := ((t:ℝ)-1)/t

theorem Size.room (s : Size m t n) : 2*(t+1) ≤ n := by
  have t0 := s.ht
  exact le_trans (show 2*(t+1) ≤ 3*t by omega) (by
    rw [s.pop]
    exact Nat.mul_le_mul_right _ (show 3 ≤ m+1 from Nat.succ_le_succ s.hm))

theorem Size.data (s : Size m t n) :
    (2:ℝ) ≤ m ∧ (2:ℝ) ≤ t ∧ 0 < (m:ℝ)*t-2 ∧ 0 < (m:ℝ)*t-1 ∧ 0 < (t:ℝ)-1 := by
  have a : (2:ℝ) ≤ m := by exact_mod_cast s.hm
  have b : (2:ℝ) ≤ t := by exact_mod_cast s.ht
  have e := mul_le_mul a b (by positivity) (by positivity)
  exact ⟨a,b,by linarith,by linarith,by linarith⟩

theorem Size.population (s : Size m t n) : (n:ℝ) = ((m:ℝ)+1)*t := by
  exact_mod_cast s.pop

theorem Size.shift_range (s : Size m t n) (hm : 3 ≤ m) :
    0 ≤ shift m t ∧ shift m t ≤ (if m = 3 then 4/5 else 5/7) ∧
      1+shift m t ≤ lower m t := by
  obtain ⟨a,b,_,g,h⟩ := s.data
  have r := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) m)
  rw [shift,lower]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ g]
    split
    · next eq => rw [eq] at r ⊢; push_cast at r ⊢; linarith only [r]
    next ne =>
      have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by have := s.hm; omega)
      linarith only [r,this]
  rw [← mul_le_mul_iff_left₀ (show 0 < (m:ℝ)*(t-1) by positivity),
    div_mul_cancel₀ _ (by positivity)]
  field_simp
  nlinarith only [a]

theorem Size.step_eq (s : Size m t n) :
    1+shift m t = (m:ℝ)*(t+1)/(m*t-1) := by
  have g := s.data.2.2.2.1
  unfold shift
  field_simp
  ring

theorem Size.scale_top (s : Size m t n) :
    kap n (t+1:ℕ) * step m t ^ 2 = kap n t * (1+shift m t) := by
  obtain ⟨a,b,_,g,_⟩ := s.data
  have h : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := s.room; omega)
  have z : 0 < (n:ℝ)-1 := by linarith
  rw [s.step_eq,kap,kap,Nat.cast_add,Nat.cast_one,step]
  rw [show (n:ℝ)-(t+1)=(m:ℝ)*t-1 by rw [s.population]; ring,
    show (n:ℝ)-t=(m:ℝ)*t by rw [s.population]; ring]
  generalize (m:ℝ)*t-1 = u at g ⊢
  field_simp

theorem Size.scale_bottom (s : Size m t n) :
    kap n (t-1:ℕ) = kap n t * lower m t * trim t ^ 2 := by
  obtain ⟨a,b,_,g,v⟩ := s.data
  have h : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := s.room; omega)
  have z : 0 < (n:ℝ)-1 := by linarith
  rw [kap,kap,Nat.cast_sub (show 1 ≤ t by have := s.ht; omega),Nat.cast_one,lower,trim]
  field_simp
  rw [s.population]
  ring

end Erdos1020.Slice.TwoLayer
end
end FileLayerShape

/- Erdos1020General/LayerPair.lean -/
section FileLayerPair
/-! The two-role block. An exact determinant bound gives 13/16,
slightly strengthening the bound sqrt(2/3) in Appendix D. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n : ℕ} {a b c h z : ℝ}

theorem two_square (p : 0 < a-c) (d : 0 ≤ a*b-c*(a+b)) (u v : ℝ) :
    c*(u+v)^2 ≤ a*u^2+b*v^2 := by
  apply le_of_mul_le_mul_left _ p
  linarith only [sq_nonneg ((a-c)*u-c*v),mul_nonneg d (sq_nonneg v)]

def diagA (h : ℝ) := (13/16:ℝ)^2-(5/16)^2/h
def diagB (w : ℝ) := (13/16:ℝ)^2*w-(5/16)^2
def crossC (h : ℝ) := (4*h-1)/16
def pairH (z : ℝ) := (2*z+6)/(2*z+3)
def pairD (z : ℝ) := (2*z+5)/(2*z+2)

theorem diag_pos (hz : 0 ≤ z) : 0 < diagA (pairH z) - crossC (pairH z) := by
  have eq : diagA (pairH z) - crossC (pairH z) =
      3*(128*z^2+498*z+267)/(512*(z+3)*(2*z+3)) := by
    unfold diagA pairH crossC
    field_simp
    ring
  rw [eq]
  positivity

theorem det_pos (hz : 0 ≤ z) :
    let a := diagA (pairH z)
    let b := diagB (pairD z)
    let c := crossC (pairH z)
    0 ≤ a*b-c*(a+b) := by
  dsimp only
  refine le_trans (b := 9*(6144*z^3+34048*z^2+45954*z+643)/
    (262144*(z+1)*(z+3)*(2*z+3))) (by positivity) (le_of_eq ?_)
  unfold diagA diagB crossC pairH pairD
  field_simp
  ring

theorem pair_square (hp : 0 < h) (w u v : ℝ)
    (test : crossC h * (u+v)^2 ≤ diagA h * u^2 + diagB w * v^2) :
    blend (1/2) (h*(blend (1/2) u v - 5/16*u/h)^2)
      ((blend (1/2) u v - 5/16*v)^2) ≤ (13/16:ℝ)^2*blend (1/2) (u^2) (w*v^2) := by
  unfold crossC diagA diagB at test
  unfold blend
  apply le_of_mul_le_mul_left _ hp
  have d := mul_le_mul_of_nonneg_left test hp.le
  field_simp at d ⊢
  linarith only [d]

theorem Size.first_block (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) (u v : ℝ) :
    blend b ((1+shift m t)*(blend b u v - damp m*u/(1+shift m t))^2)
      ((blend b u v - damp m*v)^2) ≤
      allowance m^2 * blend b (u^2) (lower m t*v^2) := by
  by_cases eq : m = 2
  · rw [two eq,eq]
    let z := (t:ℝ)-2
    have hz : 0 ≤ z := sub_nonneg.mpr s.data.2.1
    have e : (t:ℝ) = z+2 := by unfold z; ring
    have l : 1+shift 2 t = pairH z := by
      rw [shift,pairH,e]
      push_cast
      rw [show 2*(z+2)-1 = 2*z+3 by ring]
      field_simp
      ring
    have r : lower 2 t = pairD z := by
      rw [lower,pairD,e]
      push_cast
      rw [show z+2-1 = z+1 by ring]
      field_simp
      ring
    rw [l,r]
    exact pair_square (by unfold pairH; positivity) _ _ _ (two_square (diag_pos hz) (det_pos hz) u v)
  have hm : 3 ≤ m := by have := s.hm; omega
  obtain ⟨g,y,w⟩ := s.shift_range hm
  rw [damp_eq hm,show 1/2*u/(1+shift m t) = u/(2*(1+shift m t)) by
    field_simp,show 1/2*v = v/2 by ring]
  exact first hm hb bb g y w u v

end Erdos1020.Slice.TwoLayer
end
end FileLayerPair

/- Erdos1020General/LayerLabel.lean -/
section FileLayerLabel
/-! Action on a pair of centred linear functions, in the unnormalized
label coordinates. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n : ℕ} {b : ℝ}

def spin (m t n j : ℕ) (b u v w : ℝ) :=
  (m:ℝ)*blend b (-(t:ℝ)/(n-(j+1):ℕ)*u) (-((t-1:ℕ):ℝ)/(n-(j+1):ℕ)*v) +
    damp m*((j:ℝ)/(j+1:ℕ)*w)

def co (m t j : ℕ) (b : ℝ) (u v w : Fin n → ℝ) (i : Fin n) :=
  spin m t n j b (u i) (v i) (w i)

theorem Size.spin_top (s : Size m t n) (b u v : ℝ) :
    spin m t n t b u v u =
      -step m t * (blend b u (trim t*v)-damp m*u/(1+shift m t)) := by
  obtain ⟨a,z,_,g,_⟩ := s.data
  have t1 : 1 ≤ t := by have := s.ht; omega
  have e : n-(t+1) = m*t-1 := by rw [s.pop,Nat.succ_mul]; omega
  have h : 1 ≤ m*t := by have := Nat.mul_le_mul_right t s.hm; omega
  rw [spin,e,Nat.cast_sub h,Nat.cast_mul,Nat.cast_one,Nat.cast_sub t1,Nat.cast_one,
    Nat.cast_add,Nat.cast_one,s.step_eq,step,trim,blend,blend]
  generalize (m:ℝ)*t-1 = p at g ⊢
  field_simp
  ring

theorem Size.spin_bottom (s : Size m t n) (b u v : ℝ) :
    spin m t n (t-1) b u v v =
      -(blend b u (trim t*v)-damp m*(trim t*v)) := by
  obtain ⟨a,z,_,_,_⟩ := s.data
  have t1 : 1 ≤ t := by have := s.ht; omega
  have e : n-t=m*t := by rw [s.pop,Nat.succ_mul]; omega
  rw [spin,Nat.sub_add_cancel t1,e,Nat.cast_mul,Nat.cast_sub t1,Nat.cast_one,
    trim,blend,blend]
  field_simp
  ring

theorem Size.spin_bound (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) (u v : ℝ) :
    blend b (kap n (t+1:ℕ)*spin m t n t b u v u ^ 2)
      (kap n t*spin m t n (t-1) b u v v ^ 2) ≤
    allowance m ^ 2 * blend b (kap n t*u^2) (kap n (t-1:ℕ)*v^2) := by
  have p := kap_pos_nat (k := t) (n := n) (by have := s.ht; omega) (by have := s.room; omega)
  have f := mul_le_mul_of_nonneg_left (s.first_block hb bb two u (trim t*v)) p.le
  rw [s.spin_top,s.spin_bottom,mul_pow,neg_sq,neg_sq,← mul_assoc,s.scale_top,s.scale_bottom]
  unfold blend at f ⊢
  linarith only [f]

theorem Size.co_bound (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) (u v : Fin n → ℝ) :
    blend b (variance (t+1) (co m t t b u v u)) (variance t (co m t (t-1) b u v v)) ≤
      allowance m ^ 2 * blend b (variance t u) (variance (t-1) v) := by
  have h := sum_le_sum (s := univ) fun i _ => s.spin_bound hb bb two (u i) (v i)
  simpa only [blend,variance,co,sum_add_distrib,← mul_sum] using h

theorem co_lin (m t j : ℕ) (b : ℝ) (u v w : Fin n → ℝ) (X : Row n) :
    lin (co m t j b u v w) X = spin m t n j b (lin u X) (lin v X) (lin w X) := by
  simp only [lin,co,spin,blend,sum_add_distrib,← mul_sum]

theorem co_zero {u v w : Fin n → ℝ} (zu : ∑ i, u i = 0)
    (zv : ∑ i, v i = 0) (zw : ∑ i, w i = 0) (m t j : ℕ) (b : ℝ) :
    ∑ i, co m t j b u v w i = 0 := by
  simpa [lin,zu,zv,zw,spin,blend] using co_lin m t j b u v w univ

end Erdos1020.Slice.TwoLayer
end
end FileLayerLabel

/- Erdos1020General/LayerRatios.lean -/
section FileLayerRatios
/-! Explicit degree-two multipliers in the three consecutive layers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n j : ℕ}

def quad (m n j : ℕ) := (m:ℝ)^2*ratio j (n-j) 2

def capA (y z : ℝ) := (1+y)/((1-z)*(1-2*z))
def capB (y z : ℝ) := (1-y)/(1-z)
def capC (y z : ℝ) := (1-y)*(1-2*y)/(1+z)

def yVal (t : ℕ) := 1/(t:ℝ)
def zVal (m t : ℕ) := 1/((m:ℝ)*t)

theorem quad_nn (m n j : ℕ) : 0 ≤ quad m n j :=
  mul_nonneg (sq_nonneg _) (ratio_nonneg _ _ _)

theorem ratio_two (hp : 1 ≤ j) (hn : j < n) :
    ratio j (n-j) 2 = ((j:ℝ)-1)/(n-j-1)*((j:ℝ)/(n-j)) := by
  rw [ratio_step,ratio_one,Nat.cast_sub hp,Nat.cast_one,Nat.cast_sub (show 1 ≤ n-j by omega),
    Nat.cast_one,Nat.cast_sub hn.le]

theorem Size.y_range (s : Size m t n) (hm : 3 ≤ m) :
    0 ≤ yVal t ∧ yVal t ≤ 1/2 ∧ 0 ≤ zVal m t ∧ zVal m t ≤ yVal t / 3 := by
  obtain ⟨a,b,_,_,_⟩ := s.data
  refine ⟨by unfold yVal; positivity,one_div_le_one_div_of_le (by norm_num) b,
    by unfold zVal; positivity,?_⟩
  rw [yVal,zVal,div_div,mul_comm (t:ℝ)]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))

theorem Size.z_four (s : Size m t n) (hm : 4 ≤ m) : zVal m t ≤ yVal t / 4 := by
  have b := s.data.2.1
  rw [yVal,zVal,div_div,mul_comm (t:ℝ)]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))

theorem Size.q_top (s : Size m t n) :
    quad m n (t+1) = capA (yVal t) (zVal m t) := by
  have q := s.room
  obtain ⟨a,b,c,d,_⟩ := s.data
  rw [quad,ratio_two (by omega) (by omega),Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    show (n:ℝ)-(t+1)=m*(t:ℝ)-1 by rw [s.population]; ring,
    show (m:ℝ)*t-1-1=(m:ℝ)*t-2 by ring,capA,yVal,zVal,
    show 1-1/((m:ℝ)*t)=((m:ℝ)*t-1)/(m*t) by field_simp,
    show 1-2*(1/((m:ℝ)*t))=((m:ℝ)*t-2)/(m*t) by field_simp]
  field_simp [c.ne',d.ne']

theorem Size.q_mid (s : Size m t n) :
    quad m n t = capB (yVal t) (zVal m t) := by
  have q := s.room
  obtain ⟨a,b,_,d,_⟩ := s.data
  have h := s.ht
  rw [quad,ratio_two (by omega) (by omega),
    show (n:ℝ)-t=m*(t:ℝ) by rw [s.population]; ring,
    capB,yVal,zVal,show 1-1/((m:ℝ)*t)=((m:ℝ)*t-1)/(m*t) by field_simp]
  field_simp [d.ne']

theorem Size.q_bot (s : Size m t n) :
    quad m n (t-1) = capC (yVal t) (zVal m t) := by
  have q := s.room
  obtain ⟨a,b,_,_,_⟩ := s.data
  have h := s.ht
  rw [quad,ratio_two (by omega) (by omega),Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,
    show (n:ℝ)-(t-1)=m*(t:ℝ)+1 by rw [s.population]; ring,
    add_sub_cancel_right,capC,yVal,zVal,
    show 1+1/((m:ℝ)*t)=((m:ℝ)*t+1)/(m*t) by field_simp]
  field_simp
  ring

end Erdos1020.Slice.TwoLayer
end
end FileLayerRatios

/- Erdos1020General/LayerCaps.lean -/
section FileLayerCaps
/-! A rational majorant for the weighted product of degree-two factors.
All estimates use the single parameter y = 1/t and z ≤ y/4 or y/3. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n : ℕ} {b y z : ℝ}

theorem capA_le (y0 : 0 ≤ y) (y1 : y ≤ 1/2) (z1 : z ≤ y/4) :
    capA y z ≤ 1+18/7*y := by
  have g : (1-y/4)*(1-y/2) ≤ (1-z)*(1-2*z) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [capA,div_le_iff₀ (lt_of_lt_of_le
    (mul_pos (by linarith : 0 < 1-y/4) (by linarith : 0 < 1-y/2)) g)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity))
  linarith only [mul_nonneg (mul_nonneg y0 (by linarith : 0 ≤ 1-2*y))
    (by linarith : 0 ≤ 46-9*y)]

theorem capB_le (y0 : 0 ≤ y) (y1 : y ≤ 1/2) (z1 : z ≤ y/4) :
    capB y z ≤ 1-3/4*y ∧ capB y z ≤ (1-y)*(1+2/7*y) := by
  have p : 0 < 1-z := by linarith
  have a : 1-y/4 ≤ 1-z := by linarith
  rw [capB,div_le_iff₀ p,div_le_iff₀ p]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by linarith))
    nlinarith
  rw [mul_assoc]
  apply le_mul_of_one_le_right (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity))
  nlinarith

theorem capC_le (y1 : y ≤ 1/2) (z0 : 0 ≤ z) : capC y z ≤ (1-y)*(1-2*y) :=
  div_le_self (mul_nonneg (by linarith) (by linarith)) (by linarith)

theorem product_four (y0 : 0 ≤ y) (y1 : y ≤ 1/2) (z0 : 0 ≤ z) (z1 : z ≤ y/4)
    (hb : 1/3 ≤ b) (bb : b ≤ 1) :
    blend b (capA y z) (capB y z)*blend b (capB y z) (capC y z) ≤ 1 := by
  have b0 : 0 ≤ b := by linarith
  have a := blend_mono b0 bb (capA_le y0 y1 z1) (capB_le y0 y1 z1).1
  have l := blend_mono b0 bb (capB_le y0 y1 z1).2 (capC_le y1 z0)
  have f : blend b (capA y z) (capB y z) ≤ 1+41/28*y := by
    refine a.trans ?_
    unfold blend
    linarith only [mul_le_mul_of_nonneg_right hb y0]
  have g : blend b (capB y z) (capC y z) ≤ (1-y)*(1-10/21*y) := by
    refine l.trans ?_
    unfold blend
    linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg y0 (by linarith : 0 ≤ 1-y))]
  have z : 0 ≤ blend b (capB y z) (capC y z) :=
    blend_nn b0 bb (div_nonneg (by linarith) (by linarith))
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  refine (mul_le_mul f g z (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show (1+41/28*y)*(1-y) ≤ 1+13/28*y by nlinarith)
    (by linarith : 0 ≤ 1-10/21*y)).trans ?_
  nlinarith

theorem product_three (y0 : 0 ≤ y) (y1 : y ≤ 1/2) (z0 : 0 ≤ z) (z1 : z ≤ y/3)
    (hb : 1/3 ≤ b) (bb : b ≤ 1) :
    blend b (capA y z) (capB y z)*blend b (capB y z) (capC y z) ≤ 9/4 := by
  have b0 : 0 ≤ b := by linarith
  have p : 0 < 1-z := by linarith
  have h : 0 < 1-2*z := by linarith
  have l : capA y z ≤ 27/10 := by
    rw [capA,div_le_iff₀ (mul_pos p h)]
    linarith only [y1,mul_le_mul (by linarith : 5/6 ≤ 1-z) (by linarith : 2/3 ≤ 1-2*z)
      (by norm_num) p.le]
  have u : capB y z ≤ 1 := (div_le_one p).mpr (by linarith)
  have v : capC y z ≤ 1 := (capC_le y1 z0).trans
    ((mul_le_of_le_one_right (by linarith) (by linarith)).trans (by linarith))
  have a : 0 ≤ blend b (capB y z) (capC y z) :=
    blend_nn b0 bb (div_nonneg (by linarith) p.le)
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  refine (mul_le_mul (blend_mono b0 bb l u) (blend_mono b0 bb u v) a
    (blend_nn b0 bb (by norm_num) (by norm_num))).trans ?_
  unfold blend
  linarith only [hb]

theorem product_two (y0 : 0 ≤ y) (y1 : y ≤ 1/2) :
    blend (1/2) (capA y (y/2)) (capB y (y/2)) *
      blend (1/2) (capB y (y/2)) (capC y (y/2)) ≤ 1 := by
  have a : 0 < 1-y/2 := by linarith
  have h : 0 < 1-y := by linarith
  have d : 0 < 1-2*(y/2) := by linarith
  rw [← sub_nonneg]
  have z : 0 ≤ y*(8-y*(14-y*(7-2*y))) := by
    refine mul_nonneg y0 (sub_nonneg.mpr ?_)
    have g : 14-y*(7-2*y) ≤ 14 := sub_le_self _ (mul_nonneg y0 (by linarith))
    exact (mul_le_mul_of_nonneg_left g y0).trans (by linarith)
  refine le_trans (b := y*(8-y*(14-y*(7-2*y)))/((2-y)^2*(y+2)))
    (div_nonneg z (by positivity)) (le_of_eq ?_)
  have p : 0 < 2-y := by linarith
  unfold blend capA capB capC
  field_simp
  ring

end Erdos1020.Slice.TwoLayer
end
end FileLayerCaps

/- Erdos1020General/LayerNorm.lean -/
section FileLayerNorm
/-! Quadratic bounds for mixtures of two disjoint averages. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n j t m : ℕ} {a b c d p q : ℝ} {f g : Row n → ℝ}

def norm (j : ℕ) (f : Row n → ℝ) := ip j f f
def size2 (t : ℕ) (b : ℝ) (f g : Row n → ℝ) := blend b (norm t f) (norm (t-1) g)
def mean2 (t : ℕ) (b : ℝ) (f g : Row n → ℝ) := blend b (mean t f) (mean (t-1) g)
def dot2 (t : ℕ) (b : ℝ) (f g u v : Row n → ℝ) := blend b (ip t f u) (ip (t-1) g v)
def mode (n j : ℕ) := ratio j (n-j) 2

theorem norm_nn (j : ℕ) (f : Row n → ℝ) : 0 ≤ norm j f := nonneg _ _

theorem size_nn (hb : 0 ≤ b) (bb : b ≤ 1) (t : ℕ) (f g : Row n → ℝ) :
    0 ≤ size2 t b f g := blend_nn hb bb (norm_nn _ _) (norm_nn _ _)

theorem mode_nn (n j : ℕ) : 0 ≤ mode n j := ratio_nonneg _ _ _

theorem scale_norm (j : ℕ) (c : ℝ) (f : Row n → ℝ) :
    norm j (fun X => c*f X) = c^2*norm j f := by
  rw [norm,ip,scale,comm,scale,norm,ip]
  ring

theorem combination (j : ℕ) (a b : ℝ) (f g : Row n → ℝ) :
    norm j (fun X => a*f X+b*g X) =
      a^2*norm j f + 2*a*b*ip j f g + b^2*norm j g := by
  unfold norm ip
  rw [add,scale,scale,comm _ f,comm _ g,add,add,scale,scale,scale,scale,comm _ g f]
  ring

theorem cross_cost (p0 : 0 ≤ p) (q0 : 0 ≤ q) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (u : norm j f ≤ p*a) (v : norm j g ≤ q*b) :
    2*ip j f g ≤ p*b+q*a := by
  have t := (Exterior.ip_cauchy j f g).trans (mul_le_mul u v (norm_nn _ _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [t,sq_nonneg (p*b-q*a)]

theorem norm_blend (p0 : 0 ≤ p) (q0 : 0 ≤ q) (a0 : 0 ≤ a) (d0 : 0 ≤ d)
    (u : norm j f ≤ p*a) (v : norm j g ≤ q*d) (hb : 0 ≤ b) (bb : b ≤ 1) :
    norm j (fun X => blend b (f X) (g X)) ≤ blend b p q * blend b a d := by
  have h := cross_cost p0 q0 a0 d0 u v
  unfold blend
  rw [combination]
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (1-b)),
    mul_le_mul_of_nonneg_left v (sq_nonneg b),
    mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.mpr bb) hb)]

theorem mode_K (r : ℕ) (room : r+j ≤ n) (h : Van univ r 2 f) :
    norm j (K r univ f) ≤ mode n j * mode n r * norm r f := by
  have t := cross_bound (show r+j ≤ (univ : Row n).card by simpa) 2 _ h
  rw [card_univ,Fintype.card_fin,factor,ratio,ratio,div_mul_div_comm] at t
  rw [mode,mode,ratio,ratio,div_mul_div_comm,mul_comm (j.descFactorial 2:ℝ)]
  exact t

def away (m t : ℕ) (b : ℝ) (f g : Row n → ℝ) (X : Row n) :=
  (m:ℝ)*blend b (K t univ f X) (K (t-1) univ g X)

def multiplier (n t : ℕ) (b : ℝ) := blend b (mode n t) (mode n (t-1))

theorem away_one (hb : 0 ≤ b) (bb : b ≤ 1)
    (u : Van univ t 2 f) (v : Van univ (t-1) 2 g) (room : t+j ≤ n) (m : ℕ) :
    norm j (away m t b f g) ≤ quad m n j * multiplier n t b * size2 t b f g := by
  have h := norm_blend (mul_nonneg (mode_nn _ _) (mode_nn _ _))
    (mul_nonneg (mode_nn _ _) (mode_nn _ _)) (norm_nn _ _) (norm_nn _ _)
    (mode_K t room u) (mode_K (t-1) (by omega : t-1+j ≤ n) v) hb bb
  unfold away
  rw [scale_norm]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  unfold quad multiplier size2 blend mode
  ring

end Erdos1020.Slice.TwoLayer
end
end FileLayerNorm

/- Erdos1020General/LayerAway.lean -/
section FileLayerAway
/-! Disjoint averaging multiplied by m. On degree two and higher
the norm bound is 1/2 for two or three roles and 1/4 for more. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n j t m : ℕ} {a b : ℝ} {f g : Row n → ℝ}

def reserve (m : ℕ) := allowance m-damp m

theorem reserve_pos (m : ℕ) : 0 < reserve m := by
  unfold reserve allowance damp
  split_ifs <;> norm_num

theorem allowance_lo (m : ℕ) : damp m^2 ≤ allowance m^2 := by
  unfold allowance damp
  split_ifs <;> norm_num

theorem Size.cap (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) :
    blend b (quad m n (t+1)) (quad m n t) * blend b (quad m n t) (quad m n (t-1)) ≤
      (m:ℝ)^2 * reserve m^2 := by
  rw [s.q_top,s.q_mid,s.q_bot]
  by_cases e2 : m = 2
  · have h : zVal m t = yVal t / 2 := by rw [e2,zVal,yVal,div_div]; push_cast; ring
    have low : 0 ≤ yVal t := by unfold yVal; positivity
    have high : yVal t ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) s.data.2.1
    rw [two e2,h]
    exact (product_two low high).trans_eq (by norm_num [e2,reserve,allowance,damp])
  have hm : 3 ≤ m := by have := s.hm; omega
  obtain ⟨y0,y1,z0,z1⟩ := s.y_range hm
  by_cases e : m=3
  · exact (product_three y0 y1 z0 z1 hb bb).trans_eq (by norm_num [e,reserve,allowance,damp])
  have g : 4 ≤ m := by have := s.hm; omega
  refine (product_four y0 y1 z0 (s.z_four g) hb bb).trans ?_
  rw [reserve,allowance_eq hm,damp_eq hm,ite_eq_right e]
  nlinarith only [show (4:ℝ) ≤ m by exact_mod_cast g]

theorem Size.cap_scaled (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) :
    blend b (quad m n (t+1)) (quad m n t) * multiplier n t b ≤ reserve m^2 := by
  have h := s.cap hb bb two
  have x : 0 < m := by have := s.hm; omega
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (m:ℝ)^2 by positivity)
  have e : blend b (quad m n t) (quad m n (t-1)) = (m:ℝ)^2 * multiplier n t b := by
    unfold multiplier blend quad mode
    ring
  rw [e] at h
  linarith only [h]

theorem Size.away_norm (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2)
    (u : Van univ t 2 f) (v : Van univ (t-1) 2 g) :
    blend b (norm (t+1) (away m t b f g)) (norm t (away m t b f g)) ≤
      reserve m^2*size2 t b f g := by
  have room := s.room
  have b0 : 0 ≤ b := by linarith
  refine (blend_mono b0 bb
    (away_one b0 bb u v (by omega : t+(t+1) ≤ n) m)
    (away_one b0 bb u v (by omega : t+t ≤ n) m)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (s.cap_scaled hb bb two) (size_nn b0 bb t f g))
  unfold blend
  ring

theorem nested_contract (r : ℕ) (h : j ≤ r) (hn : r ≤ n) (f : Row n → ℝ) :
    norm r (nested j f) ≤ norm j f := by
  have v : Van univ j 0 f := fun _ _ e => False.elim (Nat.not_lt_zero _ e)
  simpa [norm,ip,space,ratio] using nested_bound h (show r ≤ (univ : Row n).card by simpa) 0 f v

def op (m t j : ℕ) (b : ℝ) (f g h : Row n → ℝ) (X : Row n) :=
  away m t b f g X + damp m*nested j h X

theorem op_factor (m t j : ℕ) (hj : j+1 ≤ n) (b : ℝ) (f g h : Row n → ℝ) :
    reserve m * norm (j+1) (op m t j b f g h) ≤
      allowance m * (norm (j+1) (away m t b f g) + reserve m*damp m * norm j h) := by
  have p := reserve_pos m
  have d0 := damp_pos m
  have a : 0 ≤ allowance m := by unfold reserve at p; linarith
  have u := nested_contract (j+1) (Nat.le_succ j) hj h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ reserve m*damp m)) _) a)
  simp only [norm,ip,dot,← avg_mul_left,← avg_add]
  refine avg_mono fun X _ => ?_
  unfold op
  have e : allowance m = reserve m+damp m := by simp [reserve]
  rw [e]
  linarith only [mul_nonneg d0.le (sq_nonneg (away m t b f g X - reserve m*nested j h X))]

theorem Size.higher (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2)
    (u : Van univ t 2 f) (v : Van univ (t-1) 2 g) :
    blend b (norm (t+1) (op m t t b f g f)) (norm t (op m t (t-1) b f g g)) ≤
      allowance m^2*size2 t b f g := by
  have p := reserve_pos m
  have d0 := damp_pos m
  have a : 0 ≤ allowance m := by unfold reserve at p; linarith
  have room := s.room
  have ht := s.ht
  have b0 : 0 ≤ b := by linarith
  have h := op_factor m t t (by omega : t+1 ≤ n) b f g f
  have k := op_factor m t (t-1) (by omega : t-1+1 ≤ n) b f g g
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at k
  have z := blend_mono b0 bb h k
  have d := mul_le_mul_of_nonneg_left (s.away_norm hb bb two u v) a
  apply le_of_mul_le_mul_left _ p
  unfold size2 blend at z d ⊢
  unfold reserve at z d ⊢
  linarith only [z,d]

end Erdos1020.Slice.TwoLayer
end
end FileLayerAway

/- Erdos1020General/LayerAffine.lean -/
section FileLayerAffine
/-! Separate each output layer into its constant, linear and higher
components. This step also treats an input of rank one. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n j t m r : ℕ} {f g h : Row n → ℝ} {a b : ℝ} {u : Fin n → ℝ}

theorem van_K (hr : r+j ≤ n) (p : Van univ r 2 f) : Van univ j 2 (K r univ f) :=
  p.applyK (by rw [card_univ,Fintype.card_fin]; omega)

theorem van_nested (hr : r ≤ j) (hn : j ≤ n) (p : Van univ r 2 f) :
    Van univ j 2 (nested r f) := by
  have v := van_K (by omega : r+(n-j) ≤ n) p
  have w := van_K (by omega : n-j+j ≤ n) v
  refine w.congr fun X hx => ?_
  have h := K_compl (s := (univ : Row n)) (k := j) (by simpa) r f hx
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem van_op (room : t+(j+1) ≤ n) (a : Van univ t 2 f)
    (v : Van univ (t-1) 2 g) (w : Van univ j 2 h) (m : ℕ) (b : ℝ) :
    Van univ (j+1) 2 (op m t j b f g h) := by
  intro B sub len
  unfold op away blend
  rw [add,scale,add,scale,scale,scale,van_K room a B sub len,
    van_K (by omega : t-1+(j+1) ≤ n) v B sub len,
    van_nested (Nat.le_succ j) (by omega : j+1 ≤ n) w B sub len]
  ring

theorem affine (hr : 1 ≤ r) (hn : r < n) (z : ∑ i, u i = 0)
    (v : Van univ r 2 g) (e : ∀ X ∈ space r (Fin n), f X-a-lin u X = g X) :
    mean r f = a ∧ norm r f = a^2+variance r u+norm r g := by
  have p := v.congr (g := fun X => f X-a-lin u X) (fun X hx => (e X hx).symm)
  have size : r < Fintype.card (Fin n) := by simpa
  have ne : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; exact size.le)
  have eq := variance_eq hr hn z
  have d := dot_affine size.le z z p p
  have a0 := p.recover ne (avg_lin size.le z) eq.symm
  have c : ip r (lin u) (lin u) = variance r u := by rw [eq]; simp [ip,dot,mean,sq]
  have z0 : ip r (fun X => f X-a-lin u X) (fun X => f X-a-lin u X) = norm r g :=
    avg_congr fun X hx => congrArg (fun y => y*y) (e X hx)
  rw [c,z0] at d
  exact ⟨a0.1,by rw [d,norm]; ring⟩

theorem input (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) :
    norm r f = mean r f ^ 2 + variance r (coeff r f) + norm r (rest r f) :=
  (affine hr hn (sum_coeff _ _) (van_rest hr (by simpa) f)
    (fun _ _ => rfl)).2

theorem K_affine (room : r+j ≤ n) (f : Row n → ℝ)
    {X : Row n} (hx : X ∈ space j (Fin n)) :
    K r univ (rest r f) X = K r univ f X-mean r f-
      (-(r:ℝ)/(n-j:ℕ)*lin (coeff r f) X) := by
  have c : (univ \ X).card = n-j := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(mem_powersetCard.mp hx).2]
  have d : r ≤ (univ \ X).card := by omega
  have e : lin (coeff r f) (univ \ X) = -lin (coeff r f) X := by
    rw [lin,sum_outside,sum_coeff,zero_sub]; rfl
  unfold K rest linPart
  rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr d),restricted_lin _ d,c,e]
  ring

theorem nested_affine (h : Row n → ℝ) {X : Row n} (hx : X ∈ space (j+1) (Fin n)) :
    nested j (rest j h) X = nested j h X - mean j h -
      (j:ℝ)/(j+1:ℕ)*lin (coeff j h) X := by
  have c := (mem_powersetCard.mp hx).2
  have d : j ≤ X.card := by omega
  unfold nested rest linPart
  rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr d),restricted_lin _ d,c]

def constant (m t j : ℕ) (b : ℝ) (f g h : Row n → ℝ) :=
  (m:ℝ)*mean2 t b f g + damp m*mean j h

theorem op_affine (room : t+(j+1) ≤ n) (m : ℕ) (b : ℝ) (f g h : Row n → ℝ)
    {X : Row n} (hx : X ∈ space (j+1) (Fin n)) :
    op m t j b f g h X - constant m t j b f g h -
      lin (co m t j b (coeff t f) (coeff (t-1) g) (coeff j h)) X =
      op m t j b (rest t f) (rest (t-1) g) (rest j h) X := by
  unfold op away constant mean2
  rw [co_lin,K_affine room f hx,K_affine (by omega : t-1+(j+1) ≤ n) g hx,nested_affine h hx]
  unfold spin blend
  ring

end Erdos1020.Slice.TwoLayer
end
end FileLayerAffine

/- Erdos1020General/LayerBound.lean -/
section FileLayerBound
/-! The centred operator norm on pairs of layers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n j t m : ℕ} {f g : Row n → ℝ} {a b : ℝ}

def var2 (t : ℕ) (b : ℝ) (f g : Row n → ℝ) := size2 t b f g - mean2 t b f g ^ 2

def top (m t : ℕ) (b : ℝ) (f g : Row n → ℝ) := op m t t b f g f
def bottom (m t : ℕ) (b : ℝ) (f g : Row n → ℝ) := op m t (t-1) b f g g

def drift (m : ℕ) := (m:ℝ)+damp m

theorem Size.decompose (s : Size m t n) (hj : 1 ≤ j) (jt : j ≤ t)
    (b : ℝ) (f g h : Row n → ℝ) :
    mean (j+1) (op m t j b f g h) = constant m t j b f g h ∧
    norm (j+1) (op m t j b f g h) = (constant m t j b f g h)^2 +
      variance (j+1) (co m t j b (coeff t f) (coeff (t-1) g) (coeff j h)) +
      norm (j+1) (op m t j b (rest t f) (rest (t-1) g) (rest j h)) := by
  have room := s.room
  have ht := s.ht
  have a : t+(j+1) ≤ n := by omega
  have r : t < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  exact affine (by omega) (by omega) (co_zero (sum_coeff _ _) (sum_coeff _ _) (sum_coeff _ _) _ _ _ _)
    (van_op a (van_rest (by omega) r _) (van_rest (by omega) (by omega) _)
      (van_rest hj (by omega) _) _ _) (fun X hx => op_affine a _ _ _ _ _ hx)

theorem Size.out_mean (s : Size m t n) (b : ℝ) (f g : Row n → ℝ) :
    mean2 (t+1) b (top m t b f g) (bottom m t b f g) = drift m * mean2 t b f g := by
  have h := s.ht
  have v := (s.decompose (by omega : 1 ≤ t-1) (by omega) b f g g).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at v
  rw [mean2,top,bottom,Nat.add_sub_cancel,(s.decompose (by omega) le_rfl b f g f).1,v]
  unfold constant mean2 drift blend
  ring

theorem constant_bound (m : ℕ) (hb : 0 ≤ b) (bb : b ≤ 1) (u v : ℝ) :
    let w := blend b u v
    blend b ((m*w+damp m*u)^2) ((m*w+damp m*v)^2) - (drift m*w)^2 ≤
      allowance m^2 * (blend b (u^2) (v^2)-w^2) := by
  have z : 0 ≤ blend b (u^2) (v^2)-(blend b u v)^2 := by
    unfold blend
    linarith only [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr bb)) (sq_nonneg (u-v))]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (allowance_lo m) z)
  unfold drift blend
  ring

theorem Size.operator (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) (f g : Row n → ℝ) :
    var2 (t+1) b (top m t b f g) (bottom m t b f g) ≤ allowance m^2*var2 t b f g := by
  have h := s.ht
  have r := s.room
  have t0 : t < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have u := (s.decompose (by omega : 1 ≤ t) le_rfl b f g f).2
  have v := (s.decompose (by omega : 1 ≤ t-1) (by omega) b f g g).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at v
  have z := s.higher hb bb two (van_rest (by omega) t0 f)
    (van_rest (by omega : 0 < t-1) (by omega) g)
  have first := s.co_bound hb bb two (coeff t f) (coeff (t-1) g)
  have cost := constant_bound m (by linarith : 0 ≤ b) bb (mean t f) (mean (t-1) g)
  rw [var2,var2,s.out_mean,size2,size2,top,bottom,Nat.add_sub_cancel,u,v,
    input (by omega) (by omega) f,input (by omega) (by omega) g]
  unfold constant mean2
  unfold size2 at z
  dsimp only [blend] at z first cost ⊢
  linarith only [z,first,cost]

end Erdos1020.Slice.TwoLayer
end
end FileLayerBound

/- Erdos1020General/LayerCov.lean -/
section FileLayerCov
/-! A covariance test on the direct sum with a prescribed lower bound
on the selected density. Taking that lower bound to be zero gives the
scalar test. A nonzero value is used in the marked moment matrix. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n j t m : ℕ} {a b d l : ℝ} {f g u v : Row n → ℝ}

def cov2 (t : ℕ) (b : ℝ) (f g u v : Row n → ℝ) :=
  dot2 t b f g u v - mean2 t b f g * mean2 t b u v

theorem floor_norm (hn : j ≤ n) (a : ℝ) (f : Row n → ℝ) :
    0 ≤ norm j f - 2*a*mean j f+a^2 := by
  have v := norm_nn j (fun X => f X-a)
  have he : (space j (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa)
  have e : norm j (fun X => f X-a) = norm j f - 2*a*mean j f+a^2 := by
    unfold norm ip dot mean
    rw [← avg_mul_left,← avg_sub,← avg_const he (a^2),← avg_add]
    refine avg_congr fun X _ => ?_
    ring
  exact e ▸ v

theorem var_nn (hn : t ≤ n) (hb : 0 ≤ b) (bb : b ≤ 1) (f g : Row n → ℝ) :
    0 ≤ var2 t b f g := by
  have z := blend_nn hb bb (floor_norm hn (mean2 t b f g) f)
    (floor_norm (by omega : t-1 ≤ n) (mean2 t b f g) g)
  unfold var2 size2 mean2 blend at *
  linarith only [z]

theorem mean_add (t : ℕ) (b a d : ℝ) (f g u v : Row n → ℝ) :
    mean2 t b (fun X => a*f X+d*u X) (fun X => a*g X+d*v X) =
    a*mean2 t b f g+d*mean2 t b u v := by
  simp only [mean2,blend,mean,avg_add,avg_mul_left]
  ring

theorem var_add (t : ℕ) (b a d : ℝ) (f g u v : Row n → ℝ) :
    var2 t b (fun X => a*f X+d*u X) (fun X => a*g X+d*v X) =
    a^2*var2 t b f g + 2*a*d*cov2 t b f g u v + d^2*var2 t b u v := by
  rw [var2,mean_add,size2,combination,combination]
  unfold var2 cov2 size2 dot2 blend
  ring

theorem var_cost (hn : t ≤ n) (hb : 0 ≤ b) (bb : b ≤ 1)
    (hp : 0 < a) (e : var2 t b f g ≤ a) (u v : Row n → ℝ) :
    cov2 t b f g u v ^ 2 ≤ a*var2 t b u v := by
  let c := cov2 t b f g u v
  have x := var_nn hn hb bb (fun X => (-c)*f X+a*u X) (fun X => (-c)*g X+a*v X)
  rw [var_add] at x
  apply le_of_mul_le_mul_left _ hp
  unfold c at x
  linarith only [x,mul_le_mul_of_nonneg_left e (sq_nonneg (cov2 t b f g u v))]

theorem var_cap (p : Probability t f) (q : Probability (t-1) g) (hb : 0 ≤ b) (bb : b ≤ 1)
    (lo : l ≤ mean2 t b f g) : var2 t b f g ≤ mean2 t b f g*(1-l) := by
  have h : size2 t b f g ≤ mean2 t b f g :=
    blend_mono hb bb
      (avg_mono fun X hx => mul_le_of_le_one_right (p X hx).1 (p X hx).2)
      (avg_mono fun Y hy => mul_le_of_le_one_right (q Y hy).1 (q Y hy).2)
  have z : 0 ≤ mean2 t b f g := blend_nn hb bb p.mean_range.1 q.mean_range.1
  unfold var2
  linarith only [h,mul_le_mul_of_nonneg_left lo z]

theorem dot_below (p : Probability t f) (h : ∀ X ∈ space t (Fin n), 0 < f X → a ≤ u X) :
    a * mean t f ≤ ip t f u := by
  rw [mean,← avg_mul_left]
  refine avg_mono fun X hx => ?_
  rcases (p X hx).1.eq_or_lt with z | z
  · rw [← z,mul_zero,zero_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h X hx z) z.le

end Erdos1020.Slice.TwoLayer
end
end FileLayerCov
