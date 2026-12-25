module

public import Vendor.Adapted.Far01SectionOrder
public import Vendor.Erdos1020General.Group09CertSmall

@[expose] public section

/- Adapted from Rasmus Hjulskov, v2.0.0, MIT. See Vendor/README.md.
The scalar table and inequalities are checked in the kernel. -/

/- Erdos1020General/SectionSpectral.lean -/
section SrcSectionSpectral
/-! A mixed disjointness bound. Keep degree one exactly and use the
same dimensionless cap on the two higher multipliers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n r t j : ℕ} {S : Row n} {x : ℝ}

theorem signed_floor (ht : 1 ≤ t) (hn : t ≤ n) (hj : 2 ≤ j) :
    -lo t n ≤ mult t n j := by
  have e : mult t n 2 = -lo t n := by
    have hp := ratio_pos ht hn
    rw [mult, signed, ratio_step t n 1,lo]
    field_simp
  have h : |mult t n j| ≤ |mult t n 2| := by
    simp only [mult,abs_mul,abs_signed]
    exact mul_le_mul_of_nonneg_left (ratio_antitone hn hj) (abs_nonneg _)
  rw [e,abs_neg,abs_of_nonneg (lo_nonneg _ _)] at h
  exact (abs_le.mp h).1

theorem two_factor (r t n : ℕ) :
    Slice.factor n t r 2 = lo t (n-r) * lo r (n-t) * Slice.factor n t r 1 := by
  rw [Slice.factor,ratio_step _ _ 1,ratio_step r _ 1]
  unfold lo Slice.factor
  ring

theorem comparison_mult (ht : 1 ≤ t) (ht' : t ≤ r) (room : t+r ≤ n)
    (hx : x ≤ 1) (h1 : lo t (n-t) ≤ x)
    (h2 : lo t (n-r) ≤ x) (h3 : lo r (n-t) ≤ x) (hj : 1 ≤ j) :
    Slice.factor n t r j ≤ Slice.factor n t r 1 *
      (x + (1-x)*mult t (n-t) j) := by
  have tn : t ≤ n-t := by omega
  rcases hj.eq_or_lt with rfl|jh
  · have e : mult t (n-t) 1 = 1 := by
      have hp := ratio_pos ht tn
      rw [mult,signed,pow_one]
      field_simp
    rw [e,mul_one,add_sub_cancel,mul_one]
  have hu : -x ≤ mult t (n-t) j := (neg_le_neg h1).trans (signed_floor ht tn jh)
  apply (factor_anti room (show 2 ≤ j from jh)).trans
  rw [two_factor,mul_comm _ (Slice.factor n t r 1)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ratio_nonneg _ _ _) (ratio_nonneg _ _ _))
  have p := mul_le_mul h2 h3 (lo_nonneg _ _) ((lo_nonneg _ _).trans h2)
  linarith only [p,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx)]

theorem two_sizes (ht : 1 ≤ t) (ht' : t ≤ r) (room : t+r ≤ S.card)
    (hx : x ≤ 1) (h1 : lo t (S.card-t) ≤ x)
    (h2 : lo t (S.card-r) ≤ x) (h3 : lo r (S.card-t) ≤ x)
    (f : Row n → ℝ) (hf : Van S t 1 f) :
    dot (layer r S) (K t S f) (K t S f) ≤ Slice.factor S.card t r 1 *
      (x * dot (layer t S) f f + (1-x) * dot (layer t S) (op t S f) f) := by
  let c := Slice.factor S.card t r 1
  let T := fun (g : Row n → ℝ) X =>
    c * (x * g X + (1-x) * op t S g X) - K r S (K t S g) X
  have E (g u : Row n → ℝ) : dot (layer t S) (T g) u =
      c * (x * dot (layer t S) g u + (1-x) * dot (layer t S) (op t S g) u)
        - dot (layer r S) (K t S u) (K t S g) := by
    unfold T
    rw [sub,scale,add,scale,scale,dotK]
  rw [← sub_nonneg]
  change 0 ≤ c * _ - _
  rw [← E]
  refine psd T ?_ ?_ f hf
  · intro g u
    rw [E,E,comm _ g u,symm_op _ _ g,comm (layer r S)]
  intro j hj _ g hg
  refine ⟨_, sub_nonneg.mpr (comparison_mult ht ht' room hx h1 h2 h3 hj),
    hg.lead (fun i => c * (x+(1-x)*mult t (S.card-t) i) - Slice.factor S.card t r i) ?_⟩
  intro B hB hc
  unfold T
  rw [sub,scale,add,scale,scale,op_inc (by omega) hg hB hc,
    (hg.applyK (l := r) (by omega)).dotK_inc (by omega) hB hc, hg.dotK_inc (by omega) hB hc,
    ← mul_assoc (signed _ _ _),signed,signed,mul_mul_mul_comm ((-1:ℝ)^B.card) (ratio _ _ _),
    ← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  unfold Slice.factor
  ring

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionSpectral

/- Erdos1020General/SectionRates.lean -/
section SrcSectionRates
/-! Specialize the two-rank estimate to the population off one point.
The rank-three case has lower rank two and uses the same calculation. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {S : Row n}

def gap (k r : ℕ) := 1-1/(k:ℝ)*(1/(r:ℝ))
def gap2 (k r : ℕ) := 1-2*(1/(k:ℝ))*(1/(r:ℝ))
def sigma2 (k r : ℕ) := (1/(k:ℝ))^2 * R r / (gap k r * gap2 k r)

theorem sizes (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    (r-1)+r ≤ (ground a).card ∧ (ground a).card-r = k*r-2 ∧
    (ground a).card-(r-1) = k*r-1 := by
  have large := Nat.mul_le_mul_right r hk
  rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,pop,Nat.succ_mul]
  omega

theorem lo_x {t q : ℕ} (hk : 2 ≤ k) (e : k*(t-1) ≤ q-1) :
    lo t q ≤ 1/(k:ℝ) := by
  by_cases hx : q-1 = 0
  · simp [lo,hx]
  have hx' : 0 < q-1 := by omega
  have dq : (0:ℝ) < (q-1:ℕ) := by exact_mod_cast hx'
  have dk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [lo,div_le_div_iff₀ dq dk,one_mul,mul_comm]
  exact_mod_cast e

theorem sigma_eq (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    Slice.factor (ground a).card (r-1) r 1 = sigma2 k r := by
  have h := sizes a hk hr pop
  have l : 2 < k*r := by nlinarith
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have lt : (2:ℝ) < k*(r:ℝ) := by exact_mod_cast l
  have p1 : 0 < (k:ℝ)*r-1 := by linarith
  have p2 : 0 < (k:ℝ)*r-2 := by linarith
  rw [Slice.factor,h.2.1,h.2.2,ratio_one,ratio_one,
    Nat.cast_sub (by omega : 2 ≤ k*r),Nat.cast_sub (by omega : 1 ≤ k*r),
    Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,sigma2,R,gap,gap2]
  rw [show 1-1/(k:ℝ)*(1/(r:ℝ)) = ((k:ℝ)*r-1)/(k*r:ℝ) by field_simp,
    show 1-2*(1/(k:ℝ))*(1/(r:ℝ)) = ((k:ℝ)*r-2)/(k*r:ℝ) by field_simp]
  field_simp

theorem off_spectral (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (f : Row n → ℝ) (hf : Van (ground a) (r-1) 1 f) :
    let S := ground a
    let x := 1/(k:ℝ)
    dot (layer r S) (K (r-1) S f) (K (r-1) S f) ≤ sigma2 k r *
      (x * dot (layer (r-1) S) f f + (1-x) * dot (layer (r-1) S) (op (r-1) S f) f) := by
  obtain ⟨room,e,d⟩ := sizes a hk hr pop
  have m1 : k*(r-1) = k*r-k := by rw [Nat.mul_sub,Nat.mul_one]
  have m2 : k*(r-1-1) = k*r-k-k := by rw [Nat.mul_sub,Nat.mul_one,m1]
  have hx : 1/(k:ℝ) ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)
  dsimp only
  rw [← sigma_eq a hk hr pop]
  exact two_sizes (by omega) (by omega) room hx
    (lo_x hk (by omega)) (lo_x hk (by omega)) (lo_x hk (by omega)) f hf

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionRates

/- Erdos1020General/SectionField.lean -/
section SrcSectionField
/-! The corrected blend off the last label. Its lower estimate retains
part of the useful positive slack on the last link. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def corrected (k r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  upperTest k r G H X + rate n r * upWeight k r * nested (r-1) (delta a G H) X

def paidField (k r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  upWeight k r - K r (ground a) (corrected k r a G H) Y

def keep (n k r : ℕ) := 1-rate n r*upWeight k r/lowWeight k r

theorem keep_nonneg (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) : 0 ≤ keep n k r := by
  have b := low_pos hk hr
  have le : 1/(k:ℝ) ≤ lowWeight k r := point_share hk hr
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have size := (off_size hk hr pop).1
  have nr : (0:ℝ) < (n-r:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt (off_size hk hr pop).2.1
  have e : ((n-r:ℕ):ℝ) = (k:ℝ)*r-1 := by
    rw [size,Nat.cast_sub (by nlinarith : 1 ≤ k*r),Nat.cast_mul,Nat.cast_one]
  rw [keep,sub_nonneg,div_le_one b,rate,div_mul_eq_mul_div,div_le_iff₀ nr,upWeight,e]
  have h := (div_le_iff₀ kp).mp le
  have rp : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left rp b.le]

theorem corrected_value (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (a : Fin n) (G : Family n) (H : Row n → ℝ) (h : Y ∈ layer (r-1) (ground a)) :
    paidField k r a G H Y = value k r G H (insert a Y) -
      rate n r * upWeight k r * K (r-1) (ground a) (delta a G H) Y := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  have room : r ≤ (ground a \ Y).card := by
    have := (off_size hk hr pop).2.2
    rw [card_sdiff_of_subset sub,sz,ground,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]; omega
  rw [paidField,value,K_erase,← K_nested room (delta a G H)]
  unfold K corrected
  rw [avg_add,avg_mul_left,sub_add_eq_sub_sub]

theorem hold {A B D U : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (h : B*D ≤ U) :
    (1-A/B)*U ≤ U-A*D := by
  have l := mul_le_mul_of_nonneg_left h (div_nonneg ha hb.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hb.ne'] at l
  linarith only [l]

theorem pay_corrected (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    keep n k r * (1/(k:ℝ) * (upWeight k r * lastMean r a H - c01 r a H)) ≤
    dot (layer (r-1) (ground a)) (liftPart r a H) (paidField k r a G H) := by
  have h := mul_le_mul_of_nonneg_left (last_pay a hk hr pop ls p) (keep_nonneg hk hr pop)
  rw [← short_value (off_size hk hr pop).2.2] at h
  apply h.trans
  rw [dot,← avg_mul_left]
  refine avg_mono fun Y hy => ?_
  have no : a ∉ Y := fun e => notMem_erase _ _ ((mem_powersetCard.mp hy).1 e)
  obtain ⟨lo,le⟩ := lifted ha hr p hy
  rw [mul_left_comm]
  by_cases pos : 0 < H Y
  · rw [corrected_value hk hr pop a G H hy]
    exact mul_le_mul_of_nonneg_left
      (hold (mul_nonneg (rate_pos hr (off_size hk hr pop).2.1).le (up_nonneg hk hr))
        (low_pos hk hr) (paid hk hr pop ls p pos no (ha.last Y))) lo
  have z := le_antisymm (le.trans (le_of_not_gt pos)) lo
  simp [z]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionField

/- Erdos1020General/SectionChain.lean -/
section SrcSectionChain
/-! The four successive thresholds are ordered. Taking their conditional
means before applying a square avoids introducing an extra probability space. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def Nested4 (g m h j : ℝ) : Prop := 0 ≤ j ∧ j ≤ h ∧ h ≤ m ∧ m ≤ g ∧ g ≤ 1

def mix4 (A B C D g m h j : ℝ) := A*(g-m)+B*(m-h)+C*(h-j)+D*j

theorem jensen {g m h j : ℝ} (ord : Nested4 g m h j) (A B C D : ℝ) :
    (mix4 A B C D g m h j)^2 ≤ mix4 (A^2) (B^2) (C^2) (D^2) g m h j := by
  obtain ⟨j0,jh,hm,mg,g1⟩ := ord
  let z := mix4 A B C D g m h j
  have t := mul_nonneg (sub_nonneg.mpr g1) (sq_nonneg z)
  have a := mul_nonneg (sub_nonneg.mpr mg) (sq_nonneg (z-A))
  have b := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (z-B))
  have c := mul_nonneg (sub_nonneg.mpr jh) (sq_nonneg (z-C))
  have d := mul_nonneg j0 (sq_nonneg (z-D))
  change z^2 ≤ _
  have e : z*z = z*(A*(g-m)+B*(m-h)+C*(h-j)+D*j) := rfl
  unfold mix4
  linarith only [t,a,b,c,d,e]

theorem chain (p : Pair k r G H)
    (hy : Y ∈ layer (r-1) (ground a)) :
    H Y ≤ part a (ind G) Y := by
  have out : a ∉ Y := fun h => notMem_erase _ _ ((mem_powersetCard.mp hy).1 h)
  by_cases pos : 0 < H Y
  · have e := p.insert pos out
    simpa [part,ind,e] using (p.range Y).2
  exact (le_of_not_gt pos).trans (ind_range _ _).1

theorem moved (ha : Final a) (r : ℕ) {G : Family n} (sh : IsLeftShifted G)
    {X : Row n} (hx : X ∈ layer r (ground a)) (hr : 1 ≤ r)
    (hy : Y ∈ layer (r-1) X) : part a (ind G) Y ≤ ind G X := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  obtain ⟨yx,ys⟩ := mem_powersetCard.mp hy
  obtain ⟨i,hi,off,e⟩ := Traces.one_more yx (by omega)
  have no : a ∉ X := fun h => notMem_erase _ _ (sub h)
  have ia : i ≠ a := by rintro rfl; exact no hi
  rw [← e]
  exact (decreasing_ind sh).compare (ha _ ia) off (fun h => no (yx h))

theorem conditional_chain (ha : Final a) (hr : 2 ≤ r) (p : Pair k r G H)
    {X : Row n} (hx : X ∈ layer r (ground a)) :
    Nested4 (ind G X) (nested (r-1) (part a (ind G)) X)
      (nested (r-1) H X) (nested (r-1) (liftPart r a H) X) := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have ne : (layer (r-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  have off (Y : Row n) (hy : Y ∈ layer (r-1) X) : Y ∈ layer (r-1) (ground a) :=
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp hy).1.trans sub,(mem_powersetCard.mp hy).2⟩
  refine ⟨(avg_range fun Y hy => ?_).1, avg_mono (fun Y hy => (lifted ha hr p (off Y hy)).2),
    avg_mono (fun Y hy => chain p (off Y hy)),?_,(ind_range _ _).2⟩
  · have h := lifted ha hr p (off Y hy)
    exact ⟨h.1,h.2.trans (p.range _).2⟩
  rw [← avg_const ne (ind G X)]
  exact avg_mono fun Y hy => moved ha r p.shifted hx (by omega) hy

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionChain

/- Erdos1020General/SectionCenters.lean -/
section SrcSectionCenters
/-! Means of the upper and lower sections. The mass shifted to the last
link costs nothing extra in the mean of the corrected test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def edgeOff (r : ℕ) (a : Fin n) (G : Family n) :=
  avg (layer r (ground a)) (ind G)
def edgeOn (r : ℕ) (a : Fin n) (G : Family n) :=
  avg (layer (r-1) (ground a)) (part a (ind G))

theorem off_room (a : Fin n) (h : 2*r ≤ n) : r ≤ (ground a).card := by
  rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega

theorem upper_mean (a : Fin n) (hr : 1 ≤ r) (room : 2*r ≤ n) (G : Family n) :
    edgeOff r a G = mean r (ind G) + rate n r * (mean r (ind G) - edgeOn r a G) := by
  have e := avg_insert (ground a) a (notMem_erase _ _) r hr (ind G)
  have size : ((ground a).card:ℝ)+1 = n := by
    exact_mod_cast (by rw [ground, card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]; omega : (ground a).card+1 = n)
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have large : (r:ℝ) < n := by exact_mod_cast (by omega : r < n)
  have nn := sub_pos.mpr large
  rw [size,show insert a (ground a) = univ from insert_erase (mem_univ _)] at e
  rw [mean,space,e,rate,Nat.cast_sub (by omega : r ≤ n),edgeOff,edgeOn]
  unfold part
  field_simp
  ring

theorem upper_chain (ha : Final a) (hr : 1 ≤ r) (room : 2*r ≤ n)
    (sh : IsLeftShifted G) :
    edgeOn r a G ≤ mean r (ind G) ∧ mean r (ind G) ≤ edgeOff r a G := by
  have le : edgeOn r a G ≤ edgeOff r a G := by
    unfold edgeOn
    rw [← avg_inc_marginal (off_room a room) (Nat.sub_le _ 1)]
    refine avg_mono fun X hx => ?_
    have sz := (mem_powersetCard.mp hx).2
    have ne : (layer (r-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
    rw [← avg_const ne (ind G X)]
    exact avg_mono fun Y hy => moved ha r sh hx hr hy
  have h := upper_mean a hr room G
  have pos : 0 ≤ rate n r := by unfold rate; positivity
  have e : edgeOn r a G ≤ mean r (ind G) := by
    by_contra! hlt
    linarith only [le,h,hlt,mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr hlt.le)]
  exact ⟨e,by linarith only [h,mul_nonneg pos (sub_nonneg.mpr e)]⟩

theorem mean_lift (a : Fin n) (room : 2*r ≤ n) (H : Row n → ℝ) :
    avg (layer (r-1) (ground a)) (liftPart r a H) = lastMean r a H :=
  avg_inc_marginal ((Nat.sub_le _ _).trans (off_room a room)) (Nat.sub_le _ 1) _

theorem corrected_mean (a : Fin n) (hr : 1 ≤ r) (room : 2*r ≤ n)
    (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    avg (layer r (ground a)) (corrected k r a G H) =
      offMean r a H + upWeight k r * (1+rate n r) * (mean r (ind G)-offMean r a H) := by
  have e := upper_mean a hr room G
  unfold edgeOff edgeOn at e
  unfold corrected upperTest blend nested delta offMean
  rw [avg_add,avg_add,avg_mul_left,avg_mul_left,avg_mul_left,
    avg_inc_marginal (off_room a room) (Nat.sub_le _ _),
    avg_inc_marginal (off_room a room) (Nat.sub_le _ _),avg_sub,e,upWeight]
  ring

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionCenters

/- Erdos1020General/SectionPrime.lean -/
section SrcSectionPrime
/-! The corrected blend with the diagonal cancellation test added. Its
second moment is bounded by the four-point law for any two test weights. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def primed (k r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ)
    (s phi : ℝ) (X : Row n) :=
  corrected k r a G H X - s*nested (r-1) H X + phi*nested (r-1) (liftPart r a H) X

def law (A d g h p s phi : ℝ) :=
  (A*(1+d))^2*(g-h)+(1-s)^2*(h-p)+(1-s+phi)^2*p

def center (A d g h p s phi : ℝ) := h+A*(1+d)*(g-h)-s*h+phi*p

theorem primed_mean (a : Fin n) (hr : 1 ≤ r) (room : 2*r ≤ n)
    (k : ℕ) (G : Family n) (H : Row n → ℝ) (s phi : ℝ) :
    avg (layer r (ground a)) (primed k r a G H s phi) =
      center (upWeight k r) (rate n r) (mean r (ind G))
        (offMean r a H) (lastMean r a H) s phi := by
  unfold primed nested
  rw [avg_add,avg_sub,avg_mul_left,avg_mul_left,corrected_mean a hr room,
    avg_inc_marginal (off_room a room) (Nat.sub_le _ _),
    avg_inc_marginal (off_room a room) (Nat.sub_le _ _),mean_lift a room]
  rfl

theorem primed_mix (k r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ)
    (s phi : ℝ) (X : Row n) :
    primed k r a G H s phi X =
      mix4 (upWeight k r) (upWeight k r*(1+rate n r)) (1-s) (1-s+phi)
        (ind G X) (nested (r-1) (part a (ind G)) X) (nested (r-1) H X)
          (nested (r-1) (liftPart r a H) X) := by
  unfold primed corrected upperTest blend mix4 upWeight nested delta
  rw [avg_sub]
  ring

theorem avg_mix (a : Fin n) (room : 2*r ≤ n)
    (G : Family n) (H : Row n → ℝ) (A B C D : ℝ) :
    (avg (layer r (ground a)) fun X =>
       mix4 A B C D (ind G X) (nested (r-1) (part a (ind G)) X) (nested (r-1) H X)
          (nested (r-1) (liftPart r a H) X)) =
      mix4 A B C D (edgeOff r a G) (edgeOn r a G) (offMean r a H) (lastMean r a H) := by
  unfold mix4 nested
  simp only [avg_add,avg_mul_left,avg_sub,avg_inc_marginal (off_room a room) (Nat.sub_le _ 1),
    mean_lift a room]
  rfl

theorem loss {g m A d h p s phi : ℝ} (le : m ≤ g) (hd : 0 ≤ d) :
    mix4 (A^2) ((A*(1+d))^2) ((1-s)^2) ((1-s+phi)^2)
      (g+d*(g-m)) m h p ≤ law A d g h p s phi := by
  unfold mix4 law
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg A)
    (mul_nonneg hd (add_nonneg zero_le_one hd))) (sub_nonneg.mpr le)]

theorem primed_square (hr : 2 ≤ r) (room : 2*r ≤ n) (ha : Final a)
    (p : Pair (k+1) r G H) (s phi : ℝ) :
    (avg (layer r (ground a)) fun X => (primed k r a G H s phi X)^2) ≤
      law (upWeight k r) (rate n r) (mean r (ind G))
        (offMean r a H) (lastMean r a H) s phi := by
  have h := loss (A := upWeight k r) (h := offMean r a H) (p := lastMean r a H)
    (s := s) (phi := phi) (upper_chain ha (by omega : 1 ≤ r) room p.shifted).1
    (by unfold rate; positivity : 0 ≤ rate n r)
  rw [← upper_mean a (by omega) room G,← avg_mix a room G H] at h
  refine le_trans (avg_mono fun X hx => ?_) h
  rw [primed_mix]
  exact jensen (conditional_chain ha hr p hx) _ _ _ _

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionPrime

/- Erdos1020General/SectionQuad.lean -/
section SrcSectionQuad
/-! Center the test and complete a square on the other layer. The
identity keeps the sign of the disjoint covariance explicit. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

variable {S : Row n} {t : ℕ}

def shift (f : Row n → ℝ) (p : ℝ) (X : Row n) := f X - p
def covGap (S : Row n) (t r : ℕ) (f g : Row n → ℝ) :=
  avg (layer t S) f * avg (layer r S) g - dot (layer t S) f (K r S g)

theorem fluctuation (ht : t ≤ S.card) (f : Row n → ℝ) :
    let p := avg (layer t S) f
    dot (layer t S) (shift f p) (shift f p) =
      (avg (layer t S) fun X => (f X)^2) - p^2 := by
  let p := avg (layer t S) f
  have e : (fun X => shift f p X * shift f p X) =
      fun X => (f X)^2 - 2*p * f X + p^2 := by
    funext X
    unfold shift
    ring
  dsimp only [dot]
  rw [e,avg_add,avg_sub,avg_mul_left,avg_const (powersetCard_nonempty.mpr ht)]
  unfold p
  ring

theorem vanishing (ht : t ≤ S.card) (f : Row n → ℝ) :
    Van S t 1 (shift f (avg (layer t S) f)) := by
  apply Van.centered
  unfold shift
  rw [avg_sub,avg_const (powersetCard_nonempty.mpr ht),sub_self]

theorem residual_dot (room : t+r ≤ S.card) (f g : Row n → ℝ) (q : ℝ) :
    let p := avg (layer t S) f
    dot (layer r S) (K t S (shift f p)) (shift g q) = -covGap S t r f g := by
  have ne : (layer t S).Nonempty := powersetCard_nonempty.mpr (by omega)
  dsimp only
  unfold dot shift K
  simp_rw [mul_sub]
  rw [avg_sub,avg_mul_right,avg_disj_marginal _ _ _ (by omega : r+t ≤ S.card),
    avg_sub,avg_const ne,sub_self,zero_mul,sub_zero]
  have e := dotK S t r (fun X => f X - avg (layer t S) f) g
  unfold dot K at e
  rw [e]
  simp_rw [mul_sub]
  rw [avg_sub,avg_mul_right,avg_disj_marginal _ _ _ room]
  unfold covGap dot K
  simp_rw [mul_comm _ (f _)]
  ring

theorem square_on (S : Row n) (r : ℕ) (f g : Row n → ℝ) (w : ℝ) :
    -2*w * dot (layer r S) f g ≤ dot (layer r S) f f + w^2 * dot (layer r S) g g := by
  unfold dot
  rw [← avg_mul_left,← avg_mul_left,← avg_add]
  exact avg_mono fun X _ => by linarith only [sq_nonneg (f X + w*g X)]

theorem square_gap (room : t+r ≤ S.card) (f g : Row n → ℝ) (w : ℝ) :
    let l := shift f (avg (layer t S) f)
    2*w * covGap S t r f g ≤ dot (layer r S) (K t S l) (K t S l) +
      w^2 * ((avg (layer r S) fun X => (g X)^2) - (avg (layer r S) g)^2) := by
  have e := square_on S r (K t S (shift f (avg (layer t S) f)))
    (shift g (avg (layer r S) g)) w
  rw [residual_dot room,fluctuation (by omega : r ≤ S.card)] at e
  dsimp only
  linarith only [e]

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionQuad

/- Erdos1020General/SectionTau.lean -/
section SrcSectionTau
/-! Convert the operator on the centered lower row to a covariance.
The factor on the square of the primed test simplifies to r/(kr-2). -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def tau (k r : ℕ) := (r:ℝ) / (k*r-2:ℕ)
def dropRate (n r : ℕ) := rate n r * R r

theorem tau_pos (hk : 2 ≤ k) (hr : 3 ≤ r) : 0 < tau k r :=
  div_pos (by exact_mod_cast (by omega : 0 < r))
    (by exact_mod_cast (by have := Nat.mul_le_mul_right r hk; omega : 0 < k*r-2))

theorem tau_eq (hk : 2 ≤ k) (hr : 3 ≤ r) : tau k r = (1/(k:ℝ))/gap2 k r := by
  have large := Nat.mul_le_mul_right r hk
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have lt : (2:ℝ) < k*(r:ℝ) := by exact_mod_cast (by omega : 2 < k*r)
  rw [tau,gap2,Nat.cast_sub (by omega : 2 ≤ k*r),Nat.cast_mul,Nat.cast_ofNat,
    show 1-2*(1/(k:ℝ))*(1/(r:ℝ)) = ((k:ℝ)*r-2)/(k*r:ℝ) by field_simp]
  rw [div_div_eq_mul_div]
  congr 1
  field_simp

theorem drop_pos (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) : 0 < dropRate n r := by
  have h := rate_pos (by omega : 2 ≤ r) (off_size hk (by omega) pop).2.1
  have rt : (0:ℝ) < (r-1:ℕ) := by exact_mod_cast (by omega : 0 < r-1)
  unfold dropRate R
  positivity

theorem drop_eq (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    ratio (r-1) ((ground a).card-(r-1)) 1 = dropRate n r := by
  rw [ratio_one,(sizes a hk hr pop).2.2,dropRate,rate,(off_size hk (by omega) pop).1,R]
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [mul_comm,div_mul_div_comm,mul_comm (r:ℝ),mul_div_mul_right _ _ rp.ne']

theorem sigma_tau (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    sigma2 k r = tau k r * dropRate n r := by
  rw [← sigma_eq a hk hr pop,Slice.factor,(sizes a hk hr pop).2.1,
    ← drop_eq a hk hr pop,ratio_one r, mul_comm, tau]
  rw [ratio_one,ratio_one,(sizes a hk hr pop).2.2]
  ring

theorem op_cov (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (f : Row n → ℝ) :
    let S := ground a
    let l := shift f (avg (layer (r-1) S) f)
    dropRate n r * dot (layer (r-1) S) (op (r-1) S l) l = covGap S (r-1) (r-1) f f := by
  let S := ground a
  let l := shift f (avg (layer (r-1) S) f)
  have h : dot (layer (r-1) S) (K (r-1) S l) l = -covGap S (r-1) (r-1) f f :=
    residual_dot (sub_room a (off_size hk (by omega) pop).2.2) f f _
  change dropRate n r * dot _ (fun X => _ * K (r-1) S l X) l = _
  rw [scale,h,drop_eq a hk hr pop]
  have p := drop_pos hk hr pop
  field_simp
  rfl

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionTau

/- Erdos1020General/SectionBound.lean -/
section SrcSectionBound
/-! A weighted covariance bound with an exact self-correlation term. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

theorem spectral_cost (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (f : Row n → ℝ) (hf : ∀ X ∈ layer (r-1) (ground a), 0 ≤ f X ∧ f X ≤ 1) :
    let S := ground a
    let x := 1/(k:ℝ)
    let p := avg (layer (r-1) S) f
    let l := shift f p
    dot (layer r S) (K (r-1) S l) (K (r-1) S l) ≤ tau k r *
      (dropRate n r*x*p*(1-p) + (1-x)*covGap S (r-1) (r-1) f f) := by
  let L := layer (r-1) (ground a)
  let p := avg L f
  let l := shift f p
  have room := (Nat.sub_le r 1).trans (off_room a (off_size hk (by omega) pop).2.2)
  have s := off_spectral a hk hr pop _ (vanishing room f)
  have v : dot L l l ≤ p*(1-p) := by
    have le : (avg L fun X => (f X)^2) ≤ p :=
      avg_mono fun X hx => by rw [sq]; exact mul_le_of_le_one_right (hf X hx).1 (hf X hx).2
    have e : dot L l l = (avg L fun X => (f X)^2)-p^2 := fluctuation room f
    linarith only [e,le]
  have pay : dropRate n r * dot L (op (r-1) (ground a) l) l =
      covGap (ground a) (r-1) (r-1) f f := op_cov a hk hr pop f
  have pos := mul_nonneg (drop_pos hk hr pop).le (by positivity : 0 ≤ 1/(k:ℝ))
  apply s.trans
  rw [sigma_tau a hk hr pop,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (tau_pos hk hr).le
  change dropRate n r * (1/(k:ℝ) * dot L l l +
    (1-1/(k:ℝ)) * dot L (op (r-1) (ground a) l) l) ≤
    dropRate n r * (1/(k:ℝ)) * p * (1-p) + (1-1/(k:ℝ)) * _
  rw [← pay]
  linarith only [mul_le_mul_of_nonneg_left v pos]

theorem test_cost (a : Fin n) (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (f g : Row n → ℝ) (hf : ∀ X ∈ layer (r-1) (ground a), 0 ≤ f X ∧ f X ≤ 1)
    (w V : ℝ) (hv : (avg (layer r (ground a)) fun X => (g X)^2) -
      (avg (layer r (ground a)) g)^2 ≤ V) :
    let S := ground a
    let x := 1/(k:ℝ)
    let p := avg (layer (r-1) S) f
    2*w*covGap S (r-1) r f g ≤ dropRate n r*x*p*(1-p) +
      (1-x)*covGap S (r-1) (r-1) f f + w^2*tau k r*V := by
  have cap := (sizes a hk hr pop).1
  have h := square_gap cap f g (w*tau k r)
  have sp := spectral_cost a hk hr pop f hf
  dsimp only at h sp ⊢
  apply (mul_le_mul_iff_right₀ (tau_pos hk hr)).mp
  linarith only [h,sp,mul_le_mul_of_nonneg_left hv (sq_nonneg (w*tau k r))]

def variance (A d g h p s phi : ℝ) :=
  law A d g h p s phi - (center A d g h p s phi)^2

theorem primed_cost (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (ha : Final a) (p : Pair (k+1) r G H) (s phi w : ℝ) :
    let S := ground a
    let x := 1/(k:ℝ)
    let q := lastMean r a H
    let f := liftPart r a H
    let g := primed k r a G H s phi
    let V := variance (upWeight k r) (rate n r) (mean r (ind G)) (offMean r a H) q s phi
    2*w*covGap S (r-1) r f g ≤ dropRate n r*x*q*(1-q) +
      (1-x)*covGap S (r-1) (r-1) f f + w^2*tau k r*V := by
  have room := (off_size hk (by omega) pop).2.2
  have hf : ∀ X ∈ layer (r-1) (ground a), 0 ≤ liftPart r a H X ∧ liftPart r a H X ≤ 1 := by
    intro X hx
    have h := lifted ha (by omega) p hx
    exact ⟨h.1,h.2.trans (p.range _).2⟩
  have t := test_cost a hk hr pop _ (primed k r a G H s phi) hf w _
    (sub_le_sub (primed_square (by omega) room ha p s phi)
      (le_refl ((avg (layer r (ground a)) (primed k r a G H s phi))^2)))
  dsimp only at t
  rw [mean_lift a room,primed_mean a (by omega) room] at t
  exact t

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionBound

/- Erdos1020General/SectionExpand.lean -/
section SrcSectionExpand
/-! Expand the primed covariance into its link payoff, mean correction,
cross term and diagonal term. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

variable {S : Row n} {t : ℕ}

theorem dot_split (S : Row n) (t r : ℕ) (f g h w : Row n → ℝ) (s phi : ℝ) :
    dot (layer t S) f (K r S fun X => g X - s*h X + phi*w X) =
    dot (layer t S) f (K r S g) - s*dot (layer t S) f (K r S h) +
      phi*dot (layer t S) f (K r S w) := by
  unfold dot K
  simp only [avg_add,avg_sub,avg_mul_left,mul_add,mul_sub,mul_left_comm (f _)]

theorem pay_split (S : Row n) (t r : ℕ) (f g : Row n → ℝ) (A : ℝ) :
    dot (layer t S) f (fun Y => A-K r S g Y) =
      avg (layer t S) f*A - dot (layer t S) f (K r S g) := by
  unfold dot
  simp only [mul_sub,avg_sub,avg_mul_right]

def meanCost (A d g h : ℝ) := h+A*(1+d)*(g-h)-A
def cross (r : ℕ) (a : Fin n) (H : Row n → ℝ) :=
  lastMean r a H * offMean r a H - c01 r a H

theorem primed_gap (a : Fin n) (hr : 1 ≤ r) (room : 2*r ≤ n)
    (k : ℕ) (G : Family n) (H : Row n → ℝ) (s phi : ℝ) :
    let S := ground a
    let f := liftPart r a H
    covGap S (r-1) r f (primed k r a G H s phi) =
      dot (layer (r-1) S) f (paidField k r a G H) +
      lastMean r a H * meanCost (upWeight k r) (rate n r) (mean r (ind G)) (offMean r a H) -
      s * cross r a H + phi * covGap S (r-1) (r-1) f f := by
  have cap : r-1+r ≤ (ground a).card := by
    rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  have h := dot_split (ground a) (r-1) r (liftPart r a H) (corrected k r a G H)
    (nested (r-1) H) (nested (r-1) (liftPart r a H)) s phi
  rw [shorten_right cap (Nat.sub_le _ _),shorten_right cap (Nat.sub_le _ _)] at h
  have d : dot (layer (r-1) (ground a)) (liftPart r a H) (K (r-1) (ground a) H) =
      c01 r a H := shorten_left (sub_room a room) (Nat.sub_le _ _) (part a H) H
  rw [d] at h
  have v := pay_split (ground a) (r-1) r (liftPart r a H) (corrected k r a G H) (upWeight k r)
  dsimp only
  unfold covGap
  rw [primed_mean a hr room,mean_lift a room]
  unfold primed paidField
  rw [h,v,mean_lift a room]
  unfold center meanCost cross
  ring

end Erdos1020.Slice.Ordered.Sections
end
end SrcSectionExpand
