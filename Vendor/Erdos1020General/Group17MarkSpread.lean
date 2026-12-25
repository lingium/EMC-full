module

public import Vendor.Erdos1020General.MarkCubic

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/MarkSpread.lean -/
section FileMarkSpread
/-! The two centered energies and the interval bound on the marks.
The last three centered inequalities come from moving the endpoints
by the exterior mean. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {S M T : Row n} {c : Fin n → ℝ} {a z C d w : ℝ}

def spread (w : ℝ) (S : Row n) (c : Fin n → ℝ) :=
  powMass w S (moved c (avg S c)) 2

theorem spread_nn (hw : 0 ≤ w) (S : Row n) (c : Fin n → ℝ) :
    0 ≤ spread w S c := mul_nonneg hw (sum_nonneg fun _ _ => sq_nonneg _)

theorem Frame.mark_two (p : Frame m r M T) (c : Fin n → ℝ) :
    spread (kap n r) M c = powMass (kap n r) M c 2-markScale n m r*(avg M c)^2 := by
  rw [spread,centered_two,p.size,markScale]

theorem Frame.other_two (p : Frame m r M T) (hc : ∑ i, c i = 0) :
    spread (kap n r) T c = powMass (kap n r) T c 2-markScale n m r*ratio m r*(avg M c)^2 := by
  have t := card_pos.mpr p.nonempty.2
  rw [spread,centered_two,p.mean_balance hc,p.ratio_eq,markScale]
  field_simp

theorem Frame.total_two (p : Frame m r M T) (hc : ∑ i, c i = 0) :
    spread (kap n r) M c+spread (kap n r) T c+
      markScale n m r*(1+ratio m r)*(avg M c)^2 = variance r c := by
  change _ = powMass (kap n r) univ c 2
  rw [pow_join p,p.mark_two,p.other_two hc]
  ring

theorem Frame.top_two (p : Frame m r M T) (lo : ∀ i ∈ M, a ≤ c i) (hi : ∀ i ∈ M, c i ≤ z) :
    powMass (kap n r) M c 2 / markScale n m r ≤ (z+a)*avg M c-z*a ∧
    spread (kap n r) M c / markScale n m r ≤ (z-avg M c)*(avg M c-a) := by
  have q (i) (h : i ∈ M) : c i^2 ≤ (z+a)*c i-z*a := by
    linarith only [mul_nonneg (sub_nonneg.mpr (lo _ h)) (sub_nonneg.mpr (hi _ h))]
  have e := sum_le_sum q
  rw [sum_sub_distrib,← mul_sum,K5M2.sum_eq_card_mul_avg M c,sum_const,nsmul_eq_mul,p.size] at e
  have hm := p.hm
  have s : 0 < markScale n m r := mul_pos p.kap_pos (by positivity)
  have h := mul_le_mul_of_nonneg_left e p.kap_pos.le
  rw [p.mark_two,div_le_iff₀ s,div_le_iff₀ s,markScale,powMass]
  constructor <;> linarith only [h]

theorem end_cubic (hw : 0 ≤ w) (hi : ∀ i ∈ S, c i ≤ z) :
    powMass w S c 3 ≤ z*powMass w S c 2 := by
  rw [powMass,powMass,mul_left_comm z w]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [mul_sum]
  refine sum_le_sum fun i h => ?_
  linarith only [mul_le_mul_of_nonneg_right (hi i h) (sq_nonneg (c i))]

theorem centered_ends (hw : 0 ≤ w) (lo : ∀ i ∈ S, a ≤ c i) (hi : ∀ i ∈ S, c i ≤ z)
    (b : ℝ) :
    let f := moved c b
    (a-b)*powMass w S f 2 ≤ powMass w S f 3 ∧
    powMass w S f 3 ≤ (z-b)*powMass w S f 2 ∧
    powMass w S f 4 ≤ (z+a-2*b)*powMass w S f 3-(z-b)*(a-b)*powMass w S f 2 := by
  let f := moved c b
  have l (i) (h : i ∈ S) : a-b ≤ f i := sub_le_sub (lo i h) le_rfl
  have u (i) (h : i ∈ S) : f i ≤ z-b := sub_le_sub (hi i h) le_rfl
  refine ⟨?_,end_cubic hw u,?_⟩
  · change (a-b)*powMass w S f 2 ≤ powMass w S f 3
    rw [powMass,powMass,mul_left_comm _ w]
    apply mul_le_mul_of_nonneg_left _ hw
    rw [mul_sum]
    refine sum_le_sum fun i h => ?_
    linarith only [mul_le_mul_of_nonneg_right (l i h) (sq_nonneg (f i))]
  change powMass w S f 4 ≤ (z+a-2*b)*powMass w S f 3-(z-b)*(a-b)*powMass w S f 2
  rw [powMass,powMass,powMass,mul_left_comm _ w,mul_left_comm ((z-b)*(a-b)) w,
    ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i h => ?_
  linarith only [mul_nonneg (sq_nonneg (f i))
    (mul_nonneg (sub_nonneg.mpr (l i h)) (sub_nonneg.mpr (u i h)))]

end Erdos1020.Slice.Traces
end
end FileMarkSpread

/- Erdos1020General/MarkSquare.lean -/
section FileMarkSquare
/-! The covariance test for power sums is the Gram matrix of
two-by-two minors. It is valid also when the first column vanishes. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n : ℕ} {S : Row n} {c : Fin n → ℝ} {w : ℝ} {ι : Type*} [Fintype ι]

def minor (c u : Fin n → ℝ) (i j : Fin n) := c i*u j - c j*u i

theorem minor_pair (c u v : Fin n → ℝ) (S : Row n) :
    ∑ i ∈ S, ∑ j ∈ S, minor c u i j * minor c v i j =
      2*((∑ i ∈ S, c i^2)*(∑ j ∈ S, u j*v j) -
        (∑ i ∈ S, c i*u i)*(∑ j ∈ S, c j*v j)) := by
  have e (i j : Fin n) : minor c u i j * minor c v i j =
      c i^2*(u j*v j) + u i*v i*c j^2 - c i*u i*(c j*v j) - c i*v i*(c j*u j) := by
    unfold minor
    ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  ring

theorem minor_gram (S : Row n) (c : Fin n → ℝ) (u : ι → Fin n → ℝ) :
    Positive (fun a b =>
      (∑ i ∈ S, c i^2)*(∑ i ∈ S, u a i*u b i) -
      (∑ i ∈ S, c i*u a i)*(∑ i ∈ S, c i*u b i)) := by
  have v := Positive.sum S (fun i a b => ∑ j ∈ S, minor c (u a) i j*minor c (u b) i j)
    (fun i _ => Positive.sum S (fun j a b => minor c (u a) i j*minor c (u b) i j)
      (fun j _ => Positive.outer (fun a => minor c (u a) i j)))
  have h := v.smul (by norm_num : (0:ℝ) ≤ 1/2)
  simpa only [minor_pair,← mul_assoc,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_mul] using h

theorem pow_cov (w : ℝ) (S : Row n) (c : Fin n → ℝ) (d : ι → ℕ) :
    Positive (fun i j => powMass w S c 2*powMass w S c (d i+d j) -
      powMass w S c (d i+1)*powMass w S c (d j+1)) := by
  have h := (minor_gram S c (fun i x => c x^d i)).smul (sq_nonneg w)
  refine Eq.mp (congrArg Positive ?_) h
  ext i j
  simp only [powMass,pow_add,pow_one,mul_comm (c _) (_ ^ d _)]
  ring

def conditionalPower (M : Row n) (c : Fin n → ℝ) (d : ℕ) (b : Bool) (x : Fin n) :=
  if b = true then atLabel x M * c x^d else c x^d

theorem condition_gram (hw : 0 ≤ w) (M : Row n) (c : Fin n → ℝ) (d : ι → ℕ) (b : ι → Bool) :
    Positive (fun i j => powMass w (if b i || b j then M else univ) c (d i+d j)) := by
  have h := label_gram (S := univ) (w := fun _ => w) (fun _ _ => hw)
    (fun i => conditionalPower M c (d i) (b i))
  refine Eq.mp (congrArg Positive ?_) h
  ext i j
  cases p : b i <;> cases q : b j <;>
    simp [labelGram,powMass,conditionalPower,atLabel,p,q,pow_add,ite_mul,mul_ite,
      ← mul_sum]

end Erdos1020.Slice.Traces
end
end FileMarkSquare

/- Erdos1020General/AnchorCount.lean -/
section FileAnchorCount
/-! First-order data for the number of marks. A count is linear,
even though its two indicator functions are not. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {i j : Fin n}

def number (M : Row n) (X : Row n) := (countMark M X : ℝ)
def mask (M : Row n) (d : ℕ) (X : Row n) : ℝ := if countMark M X = d then 1 else 0

theorem number_lin (M : Row n) : number M = lin (fun i => atLabel i M) := by
  ext X
  rw [number,countMark,inter_comm,← countMark,← count_indicator]
  rfl

theorem number_mean (hn : r ≤ n) (M : Row n) :
    mean r (number M) = (M.card:ℝ)*r/n := by
  rw [number_lin,linear_mean hn,lin,count_indicator,countMark,univ_inter]
  ring

theorem number_cov (hr : 1 ≤ r) (hn : r < n) (M : Row n) (f : Row n → ℝ) :
    cov r f (number M) = kap n r * ∑ i ∈ M, coeff r f i := by
  rw [cov,number_lin,arbitrary_linear hr hn,linear_mean hn.le]
  simp only [atLabel,ite_mul,zero_mul,one_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  ring

theorem scalar_gram (hr : 1 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    linearGram r f g = kap n r * ∑ i, coeff r f i*coeff r g i := by
  have room : r < Fintype.card (Fin n) := by simpa
  unfold linearGram linPart ip dot space
  rw [avg_mul_lin_sum r (lin (coeff r f))]
  simp_rw [avg_lin_coord hr room (sum_coeff r f),Fintype.card_fin,mul_left_comm _ (kap _ _),
    ← mul_sum,mul_comm (coeff r g _) (coeff r f _)]

theorem absent_pair {X : Row n} (hx : X ∈ layer (r-1) (univ \ {i,j})) : i ∉ X ∧ j ∉ X := by
  have h := (mem_powersetCard.mp hx).1
  exact ⟨fun a => (mem_sdiff.mp (h a)).2 (by simp),fun a => (mem_sdiff.mp (h a)).2 (by simp)⟩

theorem number_diff (hr : 1 ≤ r) (hn : r < n) (M : Row n) (i j : Fin n) :
    coeff r (number M) i - coeff r (number M) j = atLabel i M - atLabel j M := by
  by_cases eq : i = j
  · rw [eq,sub_self,sub_self]
  have v : (layer (r-1) (univ \ {i,j})).Nonempty := powersetCard_nonempty.mpr (by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair eq]; omega)
  rw [coeff_sub_eq_delta hr (by simpa : r < Fintype.card (Fin n)),delta,
    ← avg_const v (atLabel i M-atLabel j M)]
  refine avg_congr fun X hx => ?_
  rw [number_lin,lin,lin,sum_insert (absent_pair hx).1,sum_insert (absent_pair hx).2,
    add_sub_add_right_eq_sub]

theorem number_coeff (hr : 1 ≤ r) (hn : r < n) (M : Row n) (i : Fin n) :
    coeff r (number M) i = atLabel i M - (M.card:ℝ)/n := by
  have t := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun j (_ : j ∈ univ) => number_diff hr hn M i j)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    sum_coeff,sub_zero,count_indicator,countMark,univ_inter] at t
  have pos : 0 < n := by omega
  field_simp
  linarith only [t]

theorem number_gram (hr : 1 ≤ r) (hn : r < n) (M : Row n) (f : Row n → ℝ) :
    linearGram r (number M) f = cov r f (number M) := by
  rw [scalar_gram hr hn,number_cov hr hn]
  simp only [number_coeff hr hn,sub_mul,sum_sub_distrib,← mul_sum,sum_coeff,mul_zero,
    sub_zero,atLabel,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem number_variance (hr : 1 ≤ r) (hn : r < n) (M : Row n) :
    cov r (number M) (number M) = kap n r*M.card*(1-(M.card:ℝ)/n) := by
  rw [number_cov hr hn]
  have eq (i) (hi : i ∈ M) : coeff r (number M) i = 1-(M.card:ℝ)/n := by
    simp [number_coeff hr hn,atLabel,hi]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_assoc]

end Erdos1020.Slice.Traces
end
end FileAnchorCount

/- Erdos1020General/AnchorLinear.lean -/
section FileAnchorLinear
/-! Any feature depending only on the count projects onto a multiple
of the centered count. This determines all entries for the two masks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {i j : Fin n}

theorem Frame.within (p : Frame m r M T) : r < n :=
  have h := p.hr
  (off_size p.hm (by omega) p.ground).2.1

theorem Frame.number_var (p : Frame m r M T) :
    0 < cov r (number M) (number M) := by
  have hr := p.hr
  have hm := p.hm
  have t := p.ground
  have g : m < n := by have := Nat.mul_le_mul_left (m+1) hr; omega
  have nz : 0 < n := by omega
  rw [number_variance (by omega) p.within,p.size]
  exact mul_pos (mul_pos p.kap_pos (by positivity))
    (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast g)))

theorem count_same (hr : 1 ≤ r) (hn : r < n) (h : i ∈ M ↔ j ∈ M) (F : ℕ → ℝ) :
    coeff r (fun X => F (countMark M X)) i = coeff r (fun X => F (countMark M X)) j := by
  rw [← sub_eq_zero,coeff_sub_eq_delta hr (by simpa : r < Fintype.card (Fin n)),delta,
    avg,sum_eq_zero,zero_div]
  intro X hx
  have e : number M (insert i X) = number M (insert j X) := by
    rw [number_lin,lin,lin,sum_insert (absent_pair hx).1,sum_insert (absent_pair hx).2]
    simp only [atLabel,h]
  unfold number at e
  have b := Nat.cast_injective (R := ℝ) e
  rw [b,sub_self]

theorem Frame.count_proj (p : Frame m r M T) (F : ℕ → ℝ) :
    let f := fun X => F (countMark M X)
    ∃ a : ℝ, ∀ g : Row n → ℝ, linearGram r f g = a * cov r g (number M) := by
  obtain ⟨i,hi⟩ := p.nonempty.1
  obtain ⟨j,hj⟩ := p.nonempty.2
  have h := p.hr
  have hr : 1 ≤ r := by omega
  have jn := disjoint_right.mp p.order.disjoint hj
  let f := fun X => F (countMark M X)
  let a := coeff r f i - coeff r f j
  have e (x) : coeff r f x = a*atLabel x M + coeff r f j := by
    by_cases v : x ∈ M
    · have eq : coeff r f x = coeff r f i := count_same hr p.within (by simp [v,hi]) F
      simp [eq,a,atLabel,v]
    have eq : coeff r f x = coeff r f j := count_same hr p.within (by simp [v,jn]) F
    simp [eq,atLabel,v]
  refine ⟨a,fun g => ?_⟩
  change linearGram r f g = _
  rw [scalar_gram hr p.within,number_cov hr p.within]
  rw [sum_congr rfl (fun x _ => congrArg (· * coeff r g x) (e x))]
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,sum_coeff,mul_zero,
    add_zero,atLabel,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  ring

theorem gram_flip (r : ℕ) (f g : Row n → ℝ) : linearGram r f g = linearGram r g f :=
  comm _ _ _

theorem mask_count (r : ℕ) (M : Row n) (d : ℕ) :
    cov r (mask M d) (number M) = mean r (mask M d)*((d:ℝ)-mean r (number M)) := by
  rw [cov,mul_sub]
  congr 1
  unfold ip dot mean
  rw [← avg_mul_right]
  refine avg_congr fun X _ => ?_
  unfold mask
  split
  · rename_i h
    rw [number,h]
  simp

theorem Frame.mask_proj (p : Frame m r M T) (d : ℕ) (g : Row n → ℝ) :
    linearGram r (mask M d) g =
      mean r (mask M d)*((d:ℝ)-mean r (number M))*cov r g (number M)/
        cov r (number M) (number M) := by
  have h := p.hr
  obtain ⟨a,ha⟩ : ∃ a : ℝ, ∀ g : Row n → ℝ, linearGram r (mask M d) g =
      a * cov r g (number M) := p.count_proj (fun x => if x = d then 1 else 0)
  rw [ha g,eq_div_iff p.number_var.ne',← mask_count,
    ← number_gram (by omega) p.within M (mask M d),gram_flip,ha]
  ring

end Erdos1020.Slice.Traces
end
end FileAnchorLinear

/- Erdos1020General/AnchorSlice.lean -/
section FileAnchorSlice
/-! Exact conditional law on a slice with d marked points.
The unnormalized residual after removing d = 0,1 is a positive measure. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s r d : ℕ} {M T : Row n}

theorem block_zero (M T : Row n) (s : ℕ) (f : Row n → ℝ) :
    block s 0 M f T = avg (layer s T) f := by
  simp only [block,layer,powersetCard_zero,tsub_zero,avg,sum_singleton,empty_union,card_singleton,
    Nat.cast_one,div_one]

theorem chance_zero (s m n : ℕ) : chance s m n 0 = avoid s m n := by
  simp [chance,avoid]

theorem mask_split (hd : Disjoint M T) (sz : d ≤ min s M.card) (f : Row n → ℝ) :
    avg (layer s (M ∪ T)) (fun X => mask M d X*f X) =
      chance s M.card T.card d * block s d M f T := by
  have a := split_count hd s (fun j => if j=d then 1 else 0) f
  change _ = _ at a
  refine a.trans ?_
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq']
  by_cases t : d=0
  · subst d
    simp [block_zero,chance_zero]
  have h : d ∈ Icc 1 (min s M.card) := mem_Icc.mpr ⟨by omega,sz⟩
  rw [ite_eq_right (Ne.symm t),ite_eq_left h,zero_add]

theorem mask_mass (hd : Disjoint M T) (sz : d ≤ min s M.card) (ht : s ≤ T.card) :
    avg (layer s (M ∪ T)) (mask M d) = chance s M.card T.card d := by
  have a := mask_split hd sz (fun _ => 1)
  simpa only [block,mul_one,avg_const (powersetCard_nonempty.mpr (show s-d ≤ T.card by omega)),
    avg_const (powersetCard_nonempty.mpr (le_min_iff.mp sz).2)] using a

theorem chance_pos (sz : d ≤ min s M.card) (ht : s ≤ T.card) :
    0 < chance s M.card T.card d :=
  div_pos (mul_pos (by exact_mod_cast Nat.choose_pos (le_min_iff.mp sz).2)
    (by exact_mod_cast Nat.choose_pos (show s-d ≤ T.card by omega)))
    (by exact_mod_cast Nat.choose_pos (show s ≤ M.card+T.card by omega))

theorem Frame.mask_mean (p : Frame m r M T) (hd : d ≤ 1) :
    mean r (mask M d) = chance r M.card T.card d := by
  have h := p.room
  have a := p.hm
  have b := p.hr
  rw [mean,space,← p.all]
  exact mask_mass p.order.disjoint (by rw [p.size]; omega) (by omega)

theorem Frame.mask_ip (p : Frame m r M T) (hd : d ≤ 1) (f : Row n → ℝ) :
    ip r (mask M d) f = mean r (mask M d) * block r d M f T := by
  have a := p.hm
  have b := p.hr
  rw [p.mask_mean hd,ip,dot,space,← p.all]
  exact mask_split p.order.disjoint (by rw [p.size]; omega) f

theorem Frame.mask_cov (p : Frame m r M T) (hd : d ≤ 1) (f : Row n → ℝ) :
    cov r (mask M d) f = mean r (mask M d) * (block r d M f T-mean r f) := by
  rw [cov,p.mask_ip hd,mul_sub]

theorem mask_product (r : ℕ) (M : Row n) (i j : ℕ) :
    cov r (mask M i) (mask M j) =
      mean r (mask M i) * ((if i=j then 1 else 0)-mean r (mask M j)) := by
  rw [cov,mul_sub]
  congr 1
  unfold ip dot mean
  rw [← avg_mul_right]
  refine avg_congr fun X _ => ?_
  unfold mask
  by_cases e : countMark M X=i
  · rw [e]
  simp [e]

theorem Frame.mask_rates (p : Frame m r M T) :
    mean r (mask M 0) = failure (m+1) r ∧ mean r (mask M 1) = lowerFail (m+1) r := by
  rw [p.mask_mean (by decide : 0 ≤ 1),p.mask_mean le_rfl,chance_zero,p.old.1,p.singles.1]
  exact ⟨rfl,rfl⟩

theorem Frame.number_rates (p : Frame m r M T) :
    mean r (number M) = 1/siteScale n r ∧
    cov r (number M) (number M) = markScale n m r*(1-1/(r:ℝ)/siteScale n r) := by
  have hr := p.hr
  have hm := p.hm
  have nz : 0 < n := by have := p.within; omega
  rw [number_mean p.within.le,number_variance (by omega) p.within,p.size,
    siteScale,p.ext_eq,markScale]
  constructor <;> field_simp

end Erdos1020.Slice.Traces
end
end FileAnchorSlice

/- Erdos1020General/AnchorOff.lean -/
section FileAnchorOff
/-! The two count indicators on a disjoint upper row. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s r d : ℕ} {M T X : Row n}

theorem Frame.exterior_count (p : Frame m r M T) (X : Row n) :
    countMark M X + countMark T X = X.card := by
  have e : Disjoint (M ∩ X) (T ∩ X) :=
    p.order.disjoint.mono inter_subset_left inter_subset_left
  rw [countMark,countMark,← card_union_of_disjoint e,← union_inter_distrib_right,p.all,univ_inter]

theorem Frame.escaped (p : Frame m r M T) (hx : X ∈ space r (Fin n)) :
    (M \ X).card = M.card-countMark M X ∧
    (T \ X).card = T.card-(r-countMark M X) := by
  have t := p.exterior_count X
  rw [(mem_powersetCard.mp hx).2] at t
  rw [show r-countMark M X = countMark T X by omega,countMark,countMark,
    card_sdiff,card_sdiff,inter_comm X M,inter_comm X T]
  exact ⟨rfl,rfl⟩

theorem Frame.away_mask (p : Frame m r M T) (hx : X ∈ space r (Fin n)) (hd : d ≤ 1)
    (cnt : countMark M X ≤ 1) :
    K r univ (mask M d) X =
      chance r (M.card-countMark M X) (T.card-(r-countMark M X)) d := by
  have off : Disjoint (M \ X) (T \ X) :=
    p.order.disjoint.mono sdiff_subset sdiff_subset
  have a : (M \ X) ∪ (T \ X) = univ \ X := by rw [← union_sdiff_distrib,p.all]
  have h := p.room
  have r0 := p.hr
  have m0 := p.hm
  have b : d ≤ min r (M \ X).card := by rw [(p.escaped hx).1,p.size]; omega
  have c : r ≤ (T \ X).card := by rw [(p.escaped hx).2]; omega
  rw [K,← (p.escaped hx).1,← (p.escaped hx).2,← mask_mass off b c,a]
  refine avg_congr fun Y hy => ?_
  have e : (M \ X) ∩ Y = M ∩ Y := by
    ext i
    have q : i ∈ Y → i ∉ X := fun u => (mem_sdiff.mp ((mem_powersetCard.mp hy).1 u)).2
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [mask,mask,countMark,countMark,e]

theorem Frame.away_zero (p : Frame m r M T) (hx : X ∈ space r (Fin n))
    (cnt : countMark M X = 0) :
    K r univ (mask M 0) X = failure m r-xParam m*lowerFail m r := by
  have v := p.hr
  rw [p.away_mask hx (by decide) (by omega),cnt,tsub_zero,tsub_zero,chance_zero,p.fresh.1,
    fail_eq p.hm (by omega)]
  ring

theorem Frame.away_one (p : Frame m r M T) (hx : X ∈ space r (Fin n))
    (cnt : countMark M X = 1) :
    K r univ (mask M 0) X = failure m r ∧ K r univ (mask M 1) X = lowerFail m r := by
  have hr := p.hr
  have hm := p.hm
  have h := p.room
  have e : T.card-(r-1) = T.card-r+1 := by omega
  have z : M.card-1+(T.card-r+1) = m*r-1 := by
    have := p.after.2
    have := p.size
    omega
  have a : avoid r (M.card-1) (T.card-r+1) = failure m r := by
    rw [avoid,z,p.before.1]
  rw [p.away_mask hx (by decide : 0 ≤ 1) (by omega),p.away_mask hx le_rfl (by omega),cnt,e,
    chance_zero,singleton_ratio (by omega) (by omega),a,fail_eq p.hm (by omega)]
  refine ⟨rfl,?_⟩
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  rw [Nat.cast_add,Nat.cast_one,p.after_real,p.size,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_one,show (m:ℝ)*(r-1)-r+1=((m:ℝ)-1)*(r-1) by ring]
  field_simp

end Erdos1020.Slice.Traces
end
end FileAnchorOff

/- Erdos1020General/AnchorD.lean -/
section FileAnchorD
/-! The disjoint form on the two count indicators. These entries are
kept finite at the accumulating endpoint of the reciprocal row count. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r d : ℕ} {M T : Row n} {a : ℝ}

def diffRate (n m r : ℕ) := (failure (m+1) r-failure m r)/rate n r

theorem D_symmetric (hr : 2 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    ip r (D r f) g = ip r (D r g) f := by
  apply mul_left_cancel₀ (rate_pos hr hn).ne'
  rw [D_pair hr hn,D_pair hr hn,mul_comm (mean r f)]
  congr 1
  unfold ip space
  rw [comm _ _ g,dotK]
  exact comm _ _ _

theorem D_mask (hr : 2 ≤ r) (hn : r < n) (f : Row n → ℝ)
    (h : ∀ X ∈ space r (Fin n), countMark M X = d → K r univ f X = a) :
    ip r (D r f) (mask M d) = mean r (mask M d)*((mean r f-a)/rate n r) := by
  have e : ip r (K r univ f) (mask M d) = a * mean r (mask M d) := by
    unfold ip dot mean
    rw [← avg_mul_left]
    refine avg_congr fun X hx => ?_
    unfold mask
    split
    · rename_i cnt
      rw [h X hx cnt]
    simp
  apply mul_left_cancel₀ (rate_pos hr hn).ne'
  rw [D_pair hr hn,e]
  field_simp [ne_of_gt (rate_pos hr hn)]

theorem Frame.mask_D00 (p : Frame m r M T) :
    ip r (D r (mask M 0)) (mask M 0) =
      failure (m+1) r*(diffRate n m r + (1-xParam m*(1/(r:ℝ)))*lowerFail m r) := by
  have hr := p.hr
  have hm := p.hm
  have e : xParam m / rate n r = 1-xParam m*(1/(r:ℝ)) := by
    have q := (off_size p.hm (show 2 ≤ r by omega) p.ground).1
    have h : 0 < (n-r:ℕ) := by have := p.within; omega
    rw [rate,div_div_eq_mul_div,q,Nat.cast_sub (show 1 ≤ m*r by have := Nat.mul_le_mul_left m hr; omega),
      Nat.cast_mul,Nat.cast_one,xParam]
    field_simp
  rw [D_mask (by omega) p.within _ (fun _ hx cnt => p.away_zero hx cnt),p.mask_rates.1,
    diffRate,← e]
  ring

theorem Frame.mask_D01 (p : Frame m r M T) :
    ip r (D r (mask M 0)) (mask M 1) = lowerFail (m+1) r*diffRate n m r := by
  have hr := p.hr
  rw [D_mask (by omega) p.within _ (fun _ hx cnt => (p.away_one hx cnt).1),
    p.mask_rates.1,p.mask_rates.2,diffRate]

theorem Frame.mask_D11 (p : Frame m r M T) :
    ip r (D r (mask M 1)) (mask M 1) =
      lowerFail (m+1) r*diffRate n m r/(1-1/(r:ℝ)) := by
  have hr := p.hr
  have hm := p.hm
  have e : 0 < 1-1/(r:ℝ) := lt_of_lt_of_le (by norm_num) (denom hr)
  have hz : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [D_mask (by omega) p.within _ (fun _ hx cnt => (p.away_one hx cnt).2),
    p.mask_rates.2,diffRate,fail_eq (by omega) (by omega),fail_eq hm (by omega),
    ← mul_sub, mul_div_assoc,← mul_div_assoc,div_right_comm]
  field_simp

theorem lower_fraction (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowerFail m r = lowWeight m r/(1-1/(r:ℝ)+lowWeight m r*(1/(r:ℝ))) := by
  have u := low_pos hm hr
  have a : 0 < 1-1/(r:ℝ) := sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1<r by omega)))
  have e := weight_identity hm hr
  rw [fail_eq hm hr,upWeight] at e
  rw [eq_div_iff (by positivity)]
  linarith only [e]

theorem diff_stable (hm : 2 ≤ m) (hr : 3 ≤ r) (n : ℕ) :
    diffRate n m r = -((lowWeight m r-lowWeight (m+1) r)/rate n r)*(1-1/(r:ℝ))^2/
      ((1-1/(r:ℝ)+lowWeight m r*(1/(r:ℝ)))*(1-1/(r:ℝ)+lowWeight (m+1) r*(1/(r:ℝ)))) := by
  have h : 2 ≤ r := by omega
  have k : 2 ≤ m+1 := by omega
  have a := low_pos hm h
  have b := low_pos k h
  have t : 0 < 1-1/(r:ℝ) := lt_of_lt_of_le (by norm_num) (denom hr)
  rw [diffRate,fail_eq k h,fail_eq hm h,lower_fraction k h,lower_fraction hm h]
  have v : 0 ≤ 1/(r:ℝ) := by positivity
  generalize 1/(r:ℝ) = y at t v ⊢
  by_cases e : rate n r=0
  · simp [e]
  field_simp
  ring

end Erdos1020.Slice.Traces
end
end FileAnchorD

/- Erdos1020General/AnchorFields.lean -/
section FileAnchorFields
/-! Linear and disjoint covariances of the two test functions with
the marked count and its two indicators. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r d : ℕ} {M T : Row n}

theorem D_add (r : ℕ) (f g : Row n → ℝ) (a b : ℝ) (X : Row n) :
    D r (fun Y => a*f Y+b*g Y) X = a*D r f X+b*D r g X := by
  simp only [D,mean,K,avg_add,avg_mul_left]
  ring

theorem D_test (hm : 2 ≤ m) (hr : 2 ≤ r) (G : Family n) (H : Row n → ℝ) (X : Row n) :
    D r (upperTest m r G H) X =
      lowWeight (m+1) r * (slack m r G H X-avgSlack m r G H) := by
  have b := low_pos (by omega : 2 ≤ m+1) hr
  rw [D,Fintype.card_fin,ratio_one,slack,avgSlack,rate,← sub_div,
    ← mul_div_assoc, mul_comm (lowWeight _ _), mul_div_mul_right _ _ b.ne']
  ring

theorem D_upper (hm : 2 ≤ m) (hr : 2 ≤ r) (hn : r ≤ n)
    (G : Family n) (H : Row n → ℝ) (X : Row n) :
    D r (ind G) X = (lowWeight (m+1) r*(slack m r G H X-avgSlack m r G H) -
      lowWeight m r * secondField r H X)/upWeight m r := by
  have t := D_test hm hr G H X
  unfold upperTest blend at t
  rw [D_add] at t
  rw [eq_div_iff (up_pos hm hr).ne',second_eq hn]
  linarith only [t]

theorem test_count (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    cov r (upperTest m r G H) (number M) =
      lowWeight (m+1) r * markScale n m r * markMean m r M G H := by
  have h := p.hr
  have a := p.hm
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [number_cov (by omega) p.within,markScale,markMean]
  have e (i) : coeff r (upperTest m r G H) i = lowWeight (m+1) r * label m r G H i :=
    (mul_div_cancel₀ _ b.ne').symm
  simp_rw [e,← mul_sum,K5M2.sum_eq_card_mul_avg M (label m r G H),p.size]
  ring

def anchor (r : ℕ) (M : Row n) (H : Row n → ℝ) :=
  cov r (nested (r-1) H) (number M)

theorem Frame.upper_count (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    cov r (ind G) (number M) = (lowWeight (m+1) r * markScale n m r * markMean m r M G H -
      lowWeight m r * anchor r M H)/upWeight m r := by
  have h := p.hr
  rw [eq_div_iff (up_pos p.hm (by omega : 2 ≤ r)).ne',← test_count p,anchor]
  unfold cov upperTest blend ip dot mean
  simp only [add_mul,mul_assoc,avg_add,avg_mul_left]
  ring

theorem Frame.upper_field (p : Frame m r M T) (hd : d ≤ 1) (G : Family n) (H : Row n → ℝ) :
    ip r (D r (ind G)) (mask M d) =
      (lowWeight (m+1) r * (mean r (mask M d) *
        (block r d M (slack m r G H) T-avgSlack m r G H)) -
       lowWeight m r * (mean r (mask M d) * block r d M (secondField r H) T))/upWeight m r := by
  have h := p.hr
  have hr : 2 ≤ r := by omega
  rw [eq_div_iff (up_pos p.hm hr).ne',mul_sub (mean _ _),← p.mask_ip hd,← p.mask_ip hd]
  unfold ip dot mean
  simp only [← avg_mul_left,← avg_mul_right,← avg_sub]
  refine avg_congr fun X _ => ?_
  rw [D_upper p.hm hr p.within.le G H,mul_right_comm,div_mul_cancel₀ _ (up_pos p.hm hr).ne']
  ring

theorem Frame.lower_field (p : Frame m r M T) (hd : d ≤ 1) (H : Row n → ℝ) :
    ip r (D r (nested (r-1) H)) (mask M d) =
      mean r (mask M d) * block r d M (secondField r H) T := by
  rw [← second_eq p.within.le,← p.mask_ip hd]
  exact comm _ _ _

end Erdos1020.Slice.Traces
end
end FileAnchorFields

/- Erdos1020General/AnchorBand.lean -/
section FileAnchorBand
/-! Spectral tests after adjoining the two count indicators.
Only the lifted variance on the lower layer is increased. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {ι : Type*} [Fintype ι] {n m r : ℕ}

theorem first_gram (r : ℕ) (f : ι → Row n → ℝ) :
    Positive (fun i j => linearGram r (f i) (f j)) := by
  intro a
  unfold linearGram ip
  rw [form_dot (space r (Fin n)) a a (fun i => linPart r (f i)) (fun i => linPart r (f i))]
  exact nonneg _ _

theorem form_affine (a : ι → ℝ) (M N : ι → ι → ℝ) (b : ℝ) :
    form a a (fun i j => M i j + b*N i j) = form a a M + b*form a a N := by
  simp only [form,mul_add,sum_add_distrib,mul_left_comm (a _) b _,← mul_sum]

theorem MatrixBand.two {l h : ℝ} {M N P : ι → ι → ℝ}
    (t : MatrixBand l h M N P) :
    Positive (fun i j => N i j + l * M i j) ∧
    Positive (fun i j => h * M i j - N i j) := by
  constructor
  · intro a
    rw [form_affine]
    linarith only [(t.1 a).1]
  · intro a
    have e : (fun i j => h * M i j - N i j) = fun i j => -N i j + h*M i j := by
      ext i j
      ring
    rw [e,form_affine]
    simp only [form,mul_neg,sum_neg_distrib]
    have u := (t.1 a).2.1
    unfold form at u
    linarith only [u]

def newVar [DecidableEq ι] (r : ℕ) (F : ι → Row n → ℝ) (k : ι) (V : ℝ) (i j : ι) :=
  (if i = k ∧ j = k then V else cov r (F i) (F j)) - linearGram r (F i) (F j)

theorem one_larger [DecidableEq ι] (hr : 3 ≤ r) (hn : 2*r ≤ n) (F : ι → Row n → ℝ)
    (k : ι) {V : ℝ} (hv : cov r (F k) (F k) ≤ V) :
    MatrixBand (lo r (n-r)) (hi r (n-r)) (newVar r F k V) (W r F) (Z r F) := by
  have room : 2*r ≤ Fintype.card (Fin n) := by simpa
  suffices q : ∀ a, form a a (R r F) ≤ form a a (newVar r F k V) by
    simpa only [Fintype.card_fin] using four_tests hr room F _ q
  apply (Positive.sub_iff _ _).mp
  let u := fun i => if i = k then (1:ℝ) else 0
  have e : (fun i j => newVar r F k V i j - R r F i j) =
      fun i j => (V-cov r (F k) (F k))*(u i*u j) := by
    ext i j
    by_cases x : i = k <;> by_cases y : j = k <;> simp [newVar,R,u,x,y]
  rw [e]
  exact (Positive.outer u).smul (sub_nonneg.mpr hv)

namespace Traces
variable {M T : Row n} {G : Family n} {H : Row n → ℝ}

def liftedVar (m r : ℕ) (H : Row n → ℝ) :=
  (1-1/(r:ℝ))*(1-xParam m*(1/(r:ℝ)))*mean (r-1) H*(1-mean (r-1) H)

theorem Frame.lift_bound (p : Frame m r M T) (h : Pair (m+1) r G H) :
    cov r (nested (r-1) H) (nested (r-1) H) ≤ liftedVar m r H := by
  have hr := p.hr
  have a := h.lift_square p.within.le
  rw [lift_eq p.hm (by omega) p.ground] at a
  rw [cov,lower_identity p.within.le,liftedVar]
  linarith only [a]

def counted (M : Row n) (r : ℕ) (G : Family n) (H : Row n → ℝ) : Fin 4 → Row n → ℝ :=
  ![ind G,nested (r-1) H,mask M 0,mask M 1]

theorem Frame.anchor_band (p : Frame m r M T) (h : Pair (m+1) r G H) :
    let F := counted M r G H
    MatrixBand (lo r (n-r)) (hi r (n-r)) (newVar r F 1 (liftedVar m r H)) (W r F) (Z r F) := by
  have room : 2*r ≤ n := p.room.trans (by simpa using card_le_univ T)
  exact one_larger p.hr room (counted M r G H) 1 (p.lift_bound h)

theorem count_linear (M : Row n) (r : ℕ) (G : Family n) (H : Row n → ℝ) :
    let F : Fin 3 → Row n → ℝ := ![number M,ind G,nested (r-1) H]
    Positive (fun i j => linearGram r (F i) (F j)) := first_gram _ _

end Traces
end Erdos1020.Slice
end
end FileAnchorBand

/- Erdos1020General/BinDelete.lean -/
section FileBinDelete
/-! Conditional incidence when the upper row has zero or one mark.
The test function may refer to both members of the nested pair. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s r : ℕ} {M T X : Row n} {i : Fin n}

theorem inside_pair (hs : 1 ≤ s) (ht : s ≤ T.card) (f : Row n → Row n → ℝ) :
    avg (layer s T) (fun X => avg (layer (s-1) X) (f X)) =
      avg (layer (s-1) T) (fun Y => avg (T \ Y) (fun j => f (insert j Y) Y)) := by
  have a : T.card-s+s = T.card := Nat.sub_add_cancel ht
  have e := avg_disj_comm T (T.card-s) (s-1) (fun C Y => f (T \ C) Y)
  rw [← complement a (fun X => avg (layer (s-1) X) (f X)),e]
  refine avg_congr fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have cap : 1 + (T.card-s) = (T \ Y).card := by
    rw [card_sdiff_of_subset sub,sz]; omega
  rw [← complement cap,layer,powersetCard_one,K5M2.avg_map]
  refine avg_congr fun j hj => ?_
  have h := (mem_sdiff.mp hj).1
  have z : T \ ((T \ Y) \ {j}) = insert j Y := by
    ext x
    simp only [mem_sdiff,mem_singleton,mem_insert]
    by_cases v : x ∈ T
    · tauto
    have u : x ≠ j := by rintro rfl; contradiction
    have w : x ∉ Y := fun b => v (sub b)
    tauto
  exact congrArg (fun Z => f Z Y) z

theorem delete_mark (hr : 2 ≤ r) (sz : X.card = r-1) (off : i ∉ X) (f : Row n → ℝ) :
    avg (layer (r-1) (insert i X)) f =
      (1/(r:ℝ))*f X + (1-1/(r:ℝ))*avg (layer (r-1-1) X) (fun Y => f (insert i Y)) := by
  rw [delete_avg (by omega : 1 ≤ r) (by rw [card_insert_of_notMem off,sz]; omega),
    delete_avg (by omega) sz,sum_insert off,erase_insert off]
  have e : (∑ j ∈ X, f ((insert i X).erase j)) = ∑ j ∈ X, f (insert i (X.erase j)) := by
    refine sum_congr rfl fun j hj => ?_
    have ne : j ≠ i := by rintro rfl; contradiction
    rw [erase_insert_of_ne ne.symm]
  have h : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [e,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  field_simp

theorem single_pair (hr : 2 ≤ r) (ht : r-1 ≤ T.card) (hd : Disjoint M T)
    (f : Fin n → Row n → Row n → ℝ) :
    withMark r M T (fun i X => avg (layer (r-1) X) (f i X)) =
      (1/(r:ℝ))*avg M (fun i => avg (layer (r-1) T) (fun Y => f i (insert i Y) Y)) +
      (1-1/(r:ℝ))*avg M (fun i => avg (layer (r-1-1) T)
        (fun Y => avg (T \ Y) (fun j => f i (insert j (insert i Y)) (insert i Y)))) := by
  rw [withMark,← avg_mul_left,← avg_mul_left,← avg_add]
  refine avg_congr fun i hi => ?_
  have h := inside_pair (by omega : 1 ≤ r-1) ht (fun X Y => f i (insert i X) (insert i Y))
  simp_rw [insert_comm i] at h
  rw [← h,← avg_mul_left,← avg_mul_left,← avg_add]
  refine avg_congr fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  exact delete_mark hr sz (disjoint_left.mp (hd.mono_right sub) hi) _

end Erdos1020.Slice.Traces
end
end FileBinDelete

/- Erdos1020General/BinPowers.lean -/
section FileBinPowers
/-! Products of local powers under insertion and deletion. The factors
are indexed individually so repeated exponents keep their multiplicity. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n : ℕ} {ι : Type*} [DecidableEq ι] {X Y S T : Row n} {i : Fin n}

def power (c : Fin n → ℝ) (j : ℕ) (X : Row n) := ∑ x ∈ X, c x^j
def powers (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) (X : Row n) :=
  ∏ a ∈ p, power c (d a) X

theorem power_insert (h : i ∉ X) (c : Fin n → ℝ) (j : ℕ) :
    power c j (insert i X) = c i^j + power c j X := sum_insert h

theorem power_erase (h : i ∈ X) (c : Fin n → ℝ) (j : ℕ) :
    power c j (X.erase i) = -(c i^j) + power c j X := by
  rw [power,sum_erase_eq_sub h,power,sub_eq_neg_add]

theorem power_diff (h : Y ⊆ T) (c : Fin n → ℝ) (j : ℕ) :
    power c j (T \ Y) = power c j T - power c j Y :=
  eq_sub_of_add_eq (sum_sdiff h)

theorem powers_insert (h : i ∉ X) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    powers c d p (insert i X) =
      ∑ a ∈ p.powerset, c i^(∑ l ∈ a, d l) * powers c d (p \ a) X := by
  unfold powers
  simp_rw [power_insert h,prod_add (fun j => c i ^ d j),prod_pow_eq_pow_sum]

theorem powers_erase (h : i ∈ X) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    powers c d p (X.erase i) =
      ∑ a ∈ p.powerset, (-1:ℝ)^a.card * c i^(∑ l ∈ a, d l) * powers c d (p \ a) X := by
  unfold powers
  simp_rw [power_erase h,prod_add (fun j => -(c i ^ d j)),prod_neg,prod_pow_eq_pow_sum]

theorem mean_insert (hd : Disjoint S X) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) (j : ℕ) :
    avg S (fun i => c i^j * powers c d p (insert i X)) =
      ∑ a ∈ p.powerset, power c (j + ∑ l ∈ a, d l) S / S.card * powers c d (p \ a) X := by
  have e (i) (hi : i ∈ S) :
      c i^j * powers c d p (insert i X) =
      ∑ a ∈ p.powerset, c i^(j + ∑ l ∈ a, d l) * powers c d (p \ a) X := by
    rw [powers_insert (disjoint_left.mp hd hi),mul_sum]
    simp only [pow_add,mul_assoc]
  rw [avg_congr e, K5M2.avg_sum_fn S p.powerset
    (fun a i => c i^(j + ∑ l ∈ a, d l) * powers c d (p \ a) X)]
  exact sum_congr rfl fun a _ => avg_mul_right _ _ _

theorem mean_erase (X : Row n) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    avg X (fun i => powers c d p (X.erase i)) =
      ∑ a ∈ p.powerset, (-1:ℝ)^a.card * (power c (∑ l ∈ a, d l) X / X.card) *
        powers c d (p \ a) X := by
  rw [avg_congr (fun i hi => powers_erase hi c d p), K5M2.avg_sum_fn X p.powerset
    (fun a i => (-1:ℝ)^a.card * c i^(∑ l ∈ a, d l) * powers c d (p \ a) X)]
  refine sum_congr rfl fun a _ => ?_
  rw [avg_mul_right,avg_mul_left]
  rfl

theorem mean_unused (sub : Y ⊆ T) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    avg (T \ Y) (fun i => powers c d p (insert i Y)) =
      ∑ a ∈ p.powerset, (power c (∑ l ∈ a, d l) T - power c (∑ l ∈ a, d l) Y) /
        (T.card-Y.card:ℕ) * powers c d (p \ a) Y := by
  have h : Disjoint (T \ Y) Y := disjoint_left.mpr fun _ hj => (mem_sdiff.mp hj).2
  simpa only [zero_add,pow_zero,one_mul,power_diff sub,card_sdiff_of_subset sub] using
    mean_insert h c d p 0

theorem mean_unused_mark (sub : Y ⊆ T) (off : i ∉ T)
    (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    avg (T \ Y) (fun j => powers c d p (insert j (insert i Y))) =
      ∑ a ∈ p.powerset, (power c (∑ l ∈ a, d l) T - power c (∑ l ∈ a, d l) (insert i Y)
        + c i^(∑ l ∈ a, d l)) / (T.card-Y.card:ℕ) * powers c d (p \ a) (insert i Y) := by
  have h : Disjoint (T \ Y) (insert i Y) := by
    refine disjoint_right.mpr fun j hj hj' => ?_
    rcases mem_insert.mp hj with rfl | hy
    · exact off (mem_sdiff.mp hj').1
    exact (mem_sdiff.mp hj').2 hy
  have u : i ∉ Y := fun v => off (sub v)
  have e := mean_insert h c d p 0
  simp only [zero_add,pow_zero,one_mul,power_diff sub,card_sdiff_of_subset sub] at e
  rw [e]
  refine sum_congr rfl fun a _ => ?_
  rw [power_insert u]
  ring

end Erdos1020.Slice.Traces
end
end FileBinPowers

/- Erdos1020General/BinRaw.lean -/
section FileBinRaw
/-! Reconstruction of local products for a successful deletion.
One branch draws a uniform mark. The other draws an exterior point
outside the exterior part of the lower row. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s r : ℕ} {ι : Type*} [DecidableEq ι] {M T : Row n}

def restore (T : Row n) (s : ℕ) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι)
    (u : ℕ → ℝ) (Y : Row n) :=
  ∑ a ∈ p.powerset, (power c (∑ l ∈ a, d l) T - power c (∑ l ∈ a, d l) Y
    + u (∑ l ∈ a, d l)) / (T.card-s:ℕ) * powers c d (p \ a) Y

def markInsert (M : Row n) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι)
    (h : ℕ) (Y : Row n) :=
  ∑ a ∈ p.powerset, power c (h + ∑ l ∈ a, d l) M / M.card * powers c d (p \ a) Y

theorem raw_one (hd : Disjoint M T) (s : ℕ) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι)
    (h : ℕ) :
    withMark s M T (fun i X => c i^h * powers c d p X) =
      avg (layer (s-1) T) (markInsert M c d p h) := by
  rw [withMark,avg_swap]
  exact avg_congr fun X hx => mean_insert (hd.mono_right (mem_powersetCard.mp hx).1) c d p h

theorem lifted_zero (hr : 1 ≤ r) (ht : r ≤ T.card) (H : Row n → ℝ)
    (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    avg (layer r T) (fun X => nested (r-1) H X * powers c d p X) =
      avg (layer (r-1) T) (fun Y => H Y * restore T (r-1) c d p (fun _ => 0) Y) := by
  unfold nested
  simp only [← avg_mul_right]
  rw [inside_pair hr ht (fun X Y => H Y * powers c d p X)]
  refine avg_congr fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  rw [avg_mul_left,mean_unused sub,sz,restore]
  simp only [add_zero]

theorem lifted_one (hr : 2 ≤ r) (ht : r-1 ≤ T.card) (hd : Disjoint M T)
    (H : Row n → ℝ) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) (h : ℕ) :
    withMark r M T (fun i X => nested (r-1) H X * (c i^h * powers c d p X)) =
      (1/(r:ℝ))*avg (layer (r-1) T) (fun Y => H Y * markInsert M c d p h Y) +
      (1-1/(r:ℝ))*withMark (r-1) M T (fun i Y =>
        H Y * (c i^h * restore T (r-1-1) c d p (fun k => c i^k) Y)) := by
  unfold nested
  simp only [← avg_mul_right]
  rw [single_pair hr ht hd (fun i X Y => H Y * (c i^h * powers c d p X))]
  -- Lean 4.36. Use explicit congruence to avoid unfolding averages.
  apply congrArg₂ (· + ·)
  · apply congrArg ((1/(r:ℝ)) * ·)
    rw [avg_swap]
    refine avg_congr fun Y hy => ?_
    have a := hd.mono_right (mem_powersetCard.mp hy).1
    rw [avg_mul_left,mean_insert a]
    rfl
  apply congrArg ((1-1/(r:ℝ)) * ·)
  refine avg_congr fun i hi => avg_congr fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  rw [avg_mul_left,avg_mul_left,mean_unused_mark sub (disjoint_left.mp hd hi),sz]
  rfl

theorem lifted_full (hr : 1 ≤ r) (hn : r ≤ n) (H : Row n → ℝ)
    (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    JointAvg r (fun X Y => H Y * powers c d p X) =
      mean (r-1) (fun Y => H Y * restore univ (r-1) c d p (fun _ => 0) Y) := by
  unfold JointAvg space
  simp only [avg_mul_right]
  exact lifted_zero hr (by simpa) H c d p

theorem deleted_full (hr : 1 ≤ r) (U : Row n → ℝ) (c : Fin n → ℝ) (d : ι → ℕ)
    (p : Finset ι) :
    JointAvg r (fun X Y => U X * powers c d p Y) =
      mean r (fun X => U X * ∑ a ∈ p.powerset,
        (-1:ℝ)^a.card * (power c (∑ l ∈ a, d l) X / r) * powers c d (p \ a) X) := by
  refine avg_congr fun X hx => ?_
  have h := (mem_powersetCard.mp hx).2
  have t := mean_erase X c d p
  rw [avg,h] at t
  rw [avg_mul_left,delete_avg hr h,t]

end Erdos1020.Slice.Traces
end
end FileBinRaw

/- Erdos1020General/BinMeasure.lean -/
section FileBinMeasure
/-! Conditional expectations in the two small bins and the unnormalized
remainder. The lower bin is selected before the unused point is drawn. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s r d : ℕ} {M T : Row n}

inductive Zone where
  | whole
  | fixed (d : ℕ)
  | other

def zoneWeight (s : ℕ) (M T : Row n) (z : Zone) (X : Row n) :=
  match z with
  | .whole => 1
  | .fixed j => (chance s M.card T.card j)⁻¹ * mask M j X
  | .other => 1-mask M 0 X-mask M 1 X

theorem zone_nn (s : ℕ) (M T : Row n) (z : Zone) (X : Row n) :
    0 ≤ zoneWeight s M T z X := by
  cases z with
  | whole => exact zero_le_one
  | fixed d =>
    exact mul_nonneg (inv_nonneg.mpr (chance_nn _ _ _ _)) (by unfold mask; split <;> norm_num)
  | other =>
    simp only [zoneWeight,mask]
    split_ifs <;> first | norm_num1; done | omega

theorem zone_fixed (hd : Disjoint M T) (hu : M ∪ T = univ)
    (sz : d ≤ min s M.card) (ht : s ≤ T.card) (f : Row n → ℝ) :
    mean s (fun X => zoneWeight s M T (.fixed d) X*f X) = block s d M f T := by
  simp only [mean,space,← hu,zoneWeight,mul_assoc,avg_mul_left,mask_split hd sz,
    inv_mul_cancel_left₀ (chance_pos sz ht).ne']

theorem zone_other (hd : Disjoint M T) (hu : M ∪ T = univ)
    (sz : 1 ≤ min s M.card) (f : Row n → ℝ) :
    mean s (fun X => zoneWeight s M T .other X*f X) =
      mean s f - chance s M.card T.card 0*block s 0 M f T -
        chance s M.card T.card 1*block s 1 M f T := by
  simp only [mean,space,← hu,zoneWeight,sub_mul,one_mul,avg_sub,mask_split hd sz,
    mask_split hd (Nat.zero_le (min s M.card))]

def fromUpper (r : ℕ) (f : Row n → Row n → ℝ) (X : Row n) :=
  avg (layer (r-1) X) (f X)

def fromLower (f : Row n → Row n → ℝ) (Y : Row n) :=
  extend Y (fun X => f X Y)

theorem by_upper (r : ℕ) (w : Row n → ℝ) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => w X * f X Y) = mean r (fun X => w X * fromUpper r f X) := by
  simp only [JointAvg,mean,fromUpper,avg_mul_left]

theorem by_lower (hr : 1 ≤ r) (hn : r ≤ n) (w : Row n → ℝ) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => w Y * f X Y) = mean (r-1) (fun Y => w Y * fromLower f Y) := by
  rw [couples hr hn]
  simp only [mean,fromLower,extend,avg_mul_left]

theorem Frame.fixed_upper (p : Frame m r M T) (hd : d ≤ 1) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => zoneWeight r M T (.fixed d) X * f X Y) =
      block r d M (fromUpper r f) T := by
  have a := p.hm
  have b := p.hr
  have v := p.room
  rw [by_upper]
  exact zone_fixed p.order.disjoint p.all (by rw [p.size]; omega) (by omega) _

theorem Frame.fixed_lower (p : Frame m r M T) (hd : d ≤ 1) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => zoneWeight (r-1) M T (.fixed d) Y * f X Y) =
      block (r-1) d M (fromLower f) T := by
  have a := p.hm
  have b := p.hr
  have v := p.room
  rw [by_lower (by omega) p.within.le]
  exact zone_fixed p.order.disjoint p.all (by rw [p.size]; omega) (by omega) _

theorem Frame.other_upper (p : Frame m r M T) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => zoneWeight r M T .other X * f X Y) =
      JointAvg r f - failure (m+1) r * block r 0 M (fromUpper r f) T -
        lowerFail (m+1) r * block r 1 M (fromUpper r f) T := by
  have a := p.hm
  have b := p.hr
  rw [by_upper,zone_other p.order.disjoint p.all (by rw [p.size]; omega),chance_zero,
    p.old.1,p.singles.1]
  rfl

theorem Frame.other_lower (p : Frame m r M T) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => zoneWeight (r-1) M T .other Y * f X Y) =
      JointAvg r f - lowerFail (m+1) r * block (r-1) 0 M (fromLower f) T -
        feeLow m r * block (r-1) 1 M (fromLower f) T := by
  have a := p.hm
  have b := p.hr
  rw [by_lower (by omega) p.within.le,zone_other p.order.disjoint p.all (by rw [p.size]; omega),
    chance_zero,p.old.2,p.singles.2,couples (by omega : 1 ≤ r) p.within.le f]
  rfl

end Erdos1020.Slice.Traces
end
end FileBinMeasure

/- Erdos1020General/BinGrams.lean -/
section FileBinGrams
/-! State weights w,v,d on upper rows and h,q on lower rows. These
are the conditional means over the threshold bit. Power arguments
and the selected count use the same member of the pair. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m k r : ℕ} {ι : Type*} [Fintype ι]
variable {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}

inductive State where
  | w
  | v
  | d
  | h
  | q

def State.mass (a : State) (G : Family n) (H : Row n → ℝ) (X Y : Row n) :=
  match a with
  | .w | .h => H Y
  | .v => ind G X-H Y
  | .d => 1-ind G X
  | .q => 1-H Y

def State.select (a : State) (r : ℕ) (M T : Row n) (z : Zone) (X Y : Row n) :=
  match a with
  | .w | .v | .d => zoneWeight r M T z X
  | .h | .q => zoneWeight (r-1) M T z Y

def State.good (a : State) : Prop := a = .w ∨ a = .v

theorem flag_le (o : Pair k r G H) (hr : 1 ≤ r)
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) : H Y ≤ ind G X := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have v := (mem_powersetCard.mp hx).2
  exact insert_le o sub (by omega)

theorem State.range (a : State) (o : Pair k r G H) (hr : 1 ≤ r)
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) :
    0 ≤ a.mass G H X Y ∧ a.mass G H X Y ≤ 1 := by
  have h := o.range Y
  have g := ind_range G X
  have e := flag_le o hr hx hy
  cases a <;> simp only [mass] <;> constructor <;> linarith

theorem State.selected (a : State) (ha : a.good) (o : Pair k r G H) (hr : 1 ≤ r)
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) (pos : 0 < a.mass G H X Y) :
    X ∈ G := by
  by_contra v
  have e := flag_le o hr hx hy
  have h := (o.range Y).1
  rcases ha with rfl | rfl <;> simp only [mass,ind,ite_eq_right v] at e pos <;> linarith

theorem State.select_nn (a : State) (r : ℕ) (M T : Row n) (z : Zone) (X Y : Row n) :
    0 ≤ a.select r M T z X Y := by cases a <;> exact zone_nn _ _ _ _ _

def localGram (r : ℕ) (w : Row n → Row n → ℝ) (f : ι → Row n → Row n → ℝ) (i j : ι) :=
  JointAvg r (fun X Y => w X Y * (f i X Y * f j X Y))

theorem local_gram (r : ℕ) (w : Row n → Row n → ℝ)
    (hw : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, 0 ≤ w X Y)
    (f : ι → Row n → Row n → ℝ) : Positive (localGram r w f) :=
  Positive.avg (space r (Fin n))
    (fun X i j => avg (layer (r-1) X) (fun Y => w X Y * (f i X Y * f j X Y)))
    (fun X hx => positive_gram _ _ (fun i => f i X) (hw X hx))

theorem State.gram (a : State) (o : Pair k r G H) (hr : 1 ≤ r)
    (M T : Row n) (z : Zone) (f : ι → Row n → Row n → ℝ) :
    Positive (localGram r (fun X Y => a.select r M T z X Y * a.mass G H X Y) f) :=
  local_gram r _ (fun _ hx _ hy =>
    mul_nonneg (a.select_nn _ _ _ _ _ _) (a.range o hr hx hy).1) f

theorem State.priced (a : State) (ha : a.good) (o : Pair k r G H) (hr : 1 ≤ r)
    (M T : Row n) (z : Zone) (u : Row n → ℝ) (hu : ∀ X ∈ G, 0 ≤ u X)
    (f : ι → Row n → Row n → ℝ) :
    Positive (localGram r (fun X Y => a.select r M T z X Y * a.mass G H X Y * u X) f) := by
  refine local_gram r _ (fun X hx Y hy => ?_) f
  rcases (a.range o hr hx hy).1.eq_or_lt with v|v
  · rw [← v,mul_zero,zero_mul]
  exact mul_nonneg (mul_nonneg (a.select_nn _ _ _ _ _ _) v.le)
    (hu X (a.selected ha o hr hx hy v))

def topPrice (m r : ℕ) (H : Row n → ℝ) (X : Row n) :=
  1-lowerFail m r-mean (r-1) H+rate n r*secondField r H X

def topCap (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  slack m r G H X * (upWeight m r-rate n r*lowWeight (m+1) r*slack m r G H X)

theorem Frame.prices (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (X : Row n) (hx : X ∈ G) :
    0 ≤ slack m r G H X ∧ 0 ≤ topPrice m r H X ∧ 0 ≤ topCap m r G H X := by
  have b := p.hr
  have h := o.localizes p.hm (by omega) p.ground ls X hx
  refine ⟨h.1,?_,mul_nonneg h.1 (sub_nonneg.mpr h.2.2)⟩
  rw [topPrice,lowerFail,secondField,mul_div_cancel₀ _ (rate_pos (by omega) p.within).ne']
  linarith only [h.2.1]

end Erdos1020.Slice.Traces
end
end FileBinGrams

/- Erdos1020General/BinLower.lean -/
section FileBinLower
/-! The lower residual has the required sign after extension.
Count selection and the test functions here depend on the lower row. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {ι : Type*} [Fintype ι]
variable {M T : Row n} {G : Family n} {H : Row n → ℝ}

def lowerPrice (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  slack m r G H X - ((1-xParam m*(1/(r:ℝ)))*(upWeight m r-mean (r-1) H) +
    xParam m * secondField r H X)/lowWeight (m+1) r

theorem Frame.lower_formula (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
    (X : Row n) :
    lowerPrice m r G H X = slack m r G H X -
      1/(m:ℝ)/(rate n r * lowWeight (m+1) r) *
        (upWeight m r - mean (r-1) H + rate n r * secondField r H X) := by
  have hr := p.hr
  have hm := p.hm
  have a := rate_pos (by omega : 2 ≤ r) p.within
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [lowerPrice,xParam,← inverse_rate p.hm (by omega) p.ground]
  field_simp

theorem Frame.lower_average (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (Y : Row n) : 0 ≤ H Y * extend Y (lowerPrice m r G H) := by
  rcases (o.range Y).1.eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
  have hr := p.hr
  have t := o.lower_localizes p.hm (by omega) p.ground ls Y hz
  have u := (o.off_size_lower p.hm (by omega) p.ground hz).2
  have v := powersetCard_nonempty.mpr (show 1 ≤ Yᶜ.card by omega)
  apply mul_nonneg hz.le
  unfold extend
  simp_rw [p.lower_formula,avg_sub,avg_mul_left,avg_add,avg_const v,avg_mul_left]
  exact sub_nonneg.mpr t

theorem Frame.lower_gram (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (z : Zone) (f : ι → Row n → ℝ) :
    Positive (localGram r (fun X Y => zoneWeight (r-1) M T z Y * H Y * lowerPrice m r G H X)
      (fun i _ Y => f i Y)) := by
  have hr := p.hr
  have e : localGram r (fun X Y => zoneWeight (r-1) M T z Y * H Y * lowerPrice m r G H X)
      (fun i _ Y => f i Y) = fun i j =>
        avg (space (r-1) (Fin n)) (fun Y =>
          (zoneWeight (r-1) M T z Y * (H Y * extend Y (lowerPrice m r G H))) * (f i Y * f j Y)) := by
    ext i j
    rw [localGram,couples (by omega : 1 ≤ r) p.within.le]
    simp only [extend,avg_mul_right,avg_mul_left,mul_assoc]
  rw [e]
  exact positive_gram _ _ f (fun Y _ => mul_nonneg (zone_nn _ _ _ _ _) (p.lower_average o ls Y))

theorem Frame.upper_grams (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (a : State) (ha : a.good) (z : Zone) (f : ι → Row n → Row n → ℝ) :
    let w := fun X Y => a.select r M T z X Y * a.mass G H X Y
    Positive (localGram r (fun X Y => w X Y * slack m r G H X) f) ∧
    Positive (localGram r (fun X Y => w X Y * topPrice m r H X) f) ∧
    Positive (localGram r (fun X Y => w X Y * topCap m r G H X) f) := by
  have hr := p.hr
  have t := a.priced ha o (by omega : 1 ≤ r) M T z (ι := ι)
  exact ⟨t _ (fun X h => (p.prices o ls X h).1) f,
    t _ (fun X h => (p.prices o ls X h).2.1) f,
    t _ (fun X h => (p.prices o ls X h).2.2) f⟩

end Erdos1020.Slice.Traces
end
end FileBinLower

/- Erdos1020General/BitLaw.lean -/
section FileBitLaw
/-! Exact conditional law used in the joint spectral tests.
The threshold bit is shared by the factors of every product. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m k r : ℕ} {ι : Type*} [Fintype ι]
variable {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}

abbrev Flag (n : ℕ) := Row n × Bool
abbrev Feature (n : ℕ) := Row n → Flag n → ℝ

def bit (b : Bool) : ℝ := if b then 1 else 0
def toss (h : ℝ) (f : Bool → ℝ) := h * f true + (1-h) * f false

def flagLaw (r : ℕ) (H : Row n → ℝ) (X : Row n) (y : Flag n) : ℝ :=
  if y.1 ∈ layer (r-1) X then
    (if y.2 then H y.1 else 1-H y.1) / (layer (r-1) X).card
  else 0

def project (r : ℕ) (H : Row n → ℝ) (f : Feature n) (X : Row n) :=
  expect (flagLaw r H X) (f X)

def productMean (r : ℕ) (H : Row n → ℝ) (f g : Feature n) :=
  mean r (project r H (fun X y => f X y*g X y))

theorem project_eq (r : ℕ) (H : Row n → ℝ) (f : Feature n) (X : Row n) :
    project r H f X = avg (layer (r-1) X) (fun Y => toss (H Y) (fun b => f X (Y,b))) := by
  rw [project,expect,Fintype.sum_prod_type,avg,sum_div]
  let s := layer (r-1) X
  have e : s = univ.filter (· ∈ s) := by ext; simp
  calc
    _ = ∑ Y : Row n, if Y ∈ s then toss (H Y) (fun b => f X (Y,b)) / s.card else 0 := by
      refine sum_congr rfl fun Y _ => ?_
      rw [Fintype.sum_bool]
      by_cases hy : Y ∈ layer (r-1) X <;>
        simp [flagLaw,toss,s,hy,div_mul_eq_mul_div,add_div]
    _ = _ := by rw [← sum_filter,← e]

theorem flag_nn (o : Pair k r G H) (X : Row n) (y : Flag n) : 0 ≤ flagLaw r H X y := by
  rw [flagLaw]
  split
  · apply div_nonneg _ (Nat.cast_nonneg _)
    split
    · exact (o.range _).1
    exact sub_nonneg.mpr (o.range _).2
  exact le_rfl

theorem flag_total (H : Row n → ℝ) (hx : X ∈ space r (Fin n)) :
    ∑ y, flagLaw r H X y = 1 := by
  have ne := powersetCard_nonempty.mpr (show r-1 ≤ X.card by
    rw [(mem_powersetCard.mp hx).2]; omega)
  have e := project_eq r H (fun _ _ => 1) X
  simpa only [project,expect,mul_one,toss,add_sub_cancel,add_sub_cancel_left,
    avg_const ne] using e

theorem Frame.flag_band (p : Frame m r M T) (o : Pair (m+1) r G H) (F : ι → Feature n) :
    let f := fun i => project r H (F i)
    MatrixBand (lo r (n-r)) (hi r (n-r))
      (fun i j => productMean r H (F i) (F j) - mean r (f i)*mean r (f j) -
        linearGram r (f i) (f j)) (W r f) (Z r f) := by
  have a : 2*r ≤ Fintype.card (Fin n) := p.room.trans (by simpa using card_le_univ T)
  have h := joint p.hr a (flagLaw r H) F (fun X _ y => flag_nn o X y)
    (fun _ hx => flag_total H hx)
  rw [Joint,Fintype.card_fin] at h
  exact h

theorem product_eq (r : ℕ) (H : Row n → ℝ) (f g : Feature n) :
    productMean r H f g = JointAvg r
      (fun X Y => toss (H Y) (fun b => f X (Y,b)*g X (Y,b))) := by
  unfold productMean mean JointAvg
  exact avg_congr fun X _ => project_eq r H _ X

theorem mean_eq_bit (r : ℕ) (H : Row n → ℝ) (f : Feature n) :
    mean r (project r H f) =
      JointAvg r (fun X Y => toss (H Y) (fun b => f X (Y,b))) :=
  avg_congr fun X _ => project_eq r H f X

end Erdos1020.Slice.Traces
end
end FileBitLaw
