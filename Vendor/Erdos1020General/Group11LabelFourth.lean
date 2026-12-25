module

public import Vendor.Erdos1020General.Group10ChordSandwich
public import Vendor.EMC.Moments
public import Vendor.Erdos1020General.LayerUnion

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/LabelFourth.lean -/
section FileLabelFourth
/-! A fourth moment estimate from the exact inclusion probabilities.
The same bound works on a row and on its uniform one-point deletion. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n j r i : ℕ} {c : Fin n → ℝ} {M : ℝ}

theorem inclusion_step (hn : j < n) (hi : i ≤ j) :
    inclusionProb n j (i+1) = inclusionProb n j i * (((j:ℝ)-i)/(n-i)) := by
  rw [inclusionProb,inclusionProb,Nat.descFactorial_succ,Nat.descFactorial_succ,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_sub (hi.trans hn.le),div_mul_div_comm]
  ring

theorem inclusion_bound (hn : j < n) (hi : i ≤ j) :
    inclusionProb n j (i+1) ≤ inclusionProb n j i * ((j:ℝ)/n) := by
  rw [inclusion_step hn hi]
  have nj : (j:ℝ) < n := by exact_mod_cast hn
  have a : (i:ℝ) ≤ j := by exact_mod_cast hi
  refine mul_le_mul_of_nonneg_left ?_ (by unfold inclusionProb; positivity)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left nj.le (Nat.cast_nonneg (α := ℝ) i)]

theorem fourth_coeff (hj : 3 ≤ j) (hn : 2*j ≤ n) :
    let p := inclusionProb n j
    p 2-2*p 3+p 4 ≤ ((j:ℝ)/n)^2 ∧ p 1-7*p 2+12*p 3-6*p 4 ≤ (j:ℝ)/n := by
  have h : j < n := by omega
  have nz : 0 < n := by omega
  have cap : (j:ℝ)/n ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show 2*(j:ℝ) ≤ n by exact_mod_cast hn]
  have t (i : ℕ) : 0 ≤ inclusionProb n j i := by unfold inclusionProb; positivity
  have a := inclusion_bound h (by omega : 1 ≤ j)
  have b := (inclusion_bound h (by omega : 2 ≤ j)).trans (mul_le_mul_of_nonneg_left cap (t 2))
  have d := (inclusion_bound h hj).trans (mul_le_mul_of_nonneg_left cap (t 3))
  dsimp only
  rw [inclusionProb_one] at a ⊢
  constructor
  · linarith only [a,d,t 3]
  linarith only [b,t 4,t 2]

theorem capped_fourth (hj : 3 ≤ j) (hn : 2*j ≤ n)
    (zero : ∑ i, c i = 0) (cap : ∀ i, |c i| ≤ M) :
    let z := (j:ℝ)/n * ∑ i, c i^2
    mean j (fun X => lin c X ^ 4) ≤ 3*z^2+M^2*z := by
  have room : j ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have t : ∑ i, c i ^ 4 ≤ M^2 * ∑ i, c i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
    rw [sq_abs] at a
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (c i))]
  have e := fourth_coeff hj hn
  have p := mul_le_mul_of_nonneg_right e.1 (sq_nonneg (∑ i, c i ^ 2))
  have u := mul_le_mul_of_nonneg_right e.2 (by positivity : 0 ≤ ∑ i, c i ^ 4)
  have v := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (j:ℝ)/n)
  dsimp only [mean,space]
  rw [lin_fourth room zero,Fintype.card_fin]
  linarith only [p,u,v]

theorem fourth_rounded (hr : 4 ≤ r) (hn : 2*r ≤ n) (hj : 3 ≤ j) (le : j ≤ r)
    (zero : ∑ i, c i = 0) (cap : ∀ i, |c i| ≤ 209/200)
    (f : inflation n r ≤ 521/500) (v : variance r c ≤ 1/16) :
    mean j (fun X => lin c X ^ 4) ≤ 1343/1000 * variance r c := by
  have lt : r < n := by omega
  have pos : 0 ≤ variance r c :=
    mul_nonneg (kap_pos_nat (by omega) lt).le (by positivity)
  have h : (j:ℝ)/n * (∑ i, c i^2) ≤ 521/500 * variance r c := calc
    _ ≤ (r:ℝ)/n * (∑ i, c i ^ 2) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)) (by positivity)
    _ = inflation n r * variance r c := by rw [variance,← mul_assoc,inflate_kap (by omega) lt]
    _ ≤ _ := mul_le_mul_of_nonneg_right f pos
  have sq := pow_le_pow_left₀ (by positivity) h 2
  refine (capped_fourth hj (by omega) zero cap).trans ?_
  linarith only [sq,h,mul_le_mul_of_nonneg_left v pos,pos]

end Erdos1020.Slice
end
end FileLabelFourth

/- Erdos1020General/TailFourth.lean -/
section FileTailFourth
/-! Convexity on the two layers and a pointwise upper-tail inequality.
Only squares and fourth powers occur after clearing the factor x. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {a b x : ℝ}

theorem convex_sq (lo : 0 ≤ x) (hi : x ≤ 1) (a b : ℝ) :
    (a-x*(a-b))^2 ≤ (1-x)*a^2+x*b^2 := by
  linarith only [mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (sq_nonneg (a-b))]

theorem convex_four (lo : 0 ≤ x) (hi : x ≤ 1) (a b : ℝ) :
    (a-x*(a-b))^4 ≤ (1-x)*a^4+x*b^4 := by
  have t := pow_le_pow_left₀ (sq_nonneg _) (convex_sq lo hi a b) 2
  linarith only [t,convex_sq lo hi (a^2) (b^2)]

theorem Obstruction.reduced_bound (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    JointAvg r (fun X Y => reduced (label k r G H) (xParam k) X Y ^ 4) ≤
      1343/1000 * energy k r G H := by
  have s : 2 ≤ k := by omega
  have hn := (off_size s (by omega) pop).2.2
  have x := (x_pos s).le
  have xl : xParam k ≤ 1 := by linarith only [x_half s]
  let c := label k r G H
  have f (j : ℕ) (hj : 3 ≤ j) (le : j ≤ r) :
      mean j (fun X => lin c X ^ 4) ≤ 1343/1000 * energy k r G H :=
    fourth_rounded (by omega) hn hj le (label_zero _ _ _ _)
      (p.small_labels hk hr pop ls small) (corner_inflation hk hr pop) small
  have test : JointAvg r (fun X Y => reduced c (xParam k) X Y ^ 4) ≤
      JointAvg r (fun X Y => (1-xParam k)*lin c X ^ 4+xParam k*lin c Y ^ 4) :=
    JointAvg.mono fun X _ Y _ => convex_four x xl (lin c X) (lin c Y)
  rw [JointAvg.add,JointAvg.scale,JointAvg.scale,JointAvg.upper,
    JointAvg.lower (show r ≤ n by omega)] at test
  refine test.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (f r (by omega) le_rfl) (sub_nonneg.mpr xl),
    mul_le_mul_of_nonneg_left (f (r-1) (by omega) (by omega)) x]

theorem excess_tail (a : ℝ) (h : 1 ≤ a) : a*(a-1) ≤ 4/27*a^4 ∧ (a-1)^2 ≤ a^4/16 := by
  have u : 0 ≤ a := by linarith
  constructor
  · linarith only [mul_nonneg (mul_nonneg u (show 0 ≤ a+3 by linarith)) (sq_nonneg (2*a-3))]
  have z : a-1 ≤ a^2/4 := by linarith only [sq_nonneg (a-2)]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) z 2]

theorem tail_pay {H U R u W q : ℝ} (xp : 0 ≤ x) (h : 0 ≤ H) (h' : H ≤ 1)
    (hu : 0 ≤ H*U) (mean : u ≤ 0) (e : U = R+u+W+x*q) :
    x*(H*R*U-H*U) ≤ (4/27*x+83/128*x^2)*R^4 + 1/40*W^2 + (2/3*x^2)*q^2 := by
  have pay : 0 ≤ (4/27*x+83/128*x^2)*R^4 + 1/40*W^2 + (2/3*x^2)*q^2 := by positivity
  rcases le_total R 1 with a | b
  · refine le_trans ?_ pay
    linarith only [mul_nonneg (mul_nonneg xp hu) (sub_nonneg.mpr a)]
  by_cases z : 0 < H
  · have pu := nonneg_of_mul_nonneg_right hu z
    have le : x*(H*R*U-H*U) ≤ x*(U*(R-1)) := by
      linarith only [mul_nonneg (mul_nonneg xp (mul_nonneg pu (sub_nonneg.mpr b)))
        (sub_nonneg.mpr h')]
    refine le.trans ?_
    obtain ⟨l,t⟩ := excess_tail R b
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left l xp,
      mul_le_mul_of_nonneg_left t (sq_nonneg x),sq_nonneg (W-20*x*(R-1)),
      mul_nonneg (sq_nonneg x) (sq_nonneg (4*q-3*(R-1))),
      mul_nonpos_of_nonpos_of_nonneg mean (mul_nonneg xp (sub_nonneg.mpr b))]
  have t := le_antisymm (le_of_not_gt z) h
  simpa [t] using pay

end Erdos1020.Slice
end
end FileTailFourth

/- Erdos1020General/TailClose.lean -/
section FileTailClose
/-! The projected boundary has too much mass to have energy at most 1/16.
Together with the strip bounds this removes the energy hypothesis. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem Pair.active (p : Pair k r G H) (hr : 1 ≤ r)
    {X Y : Row n} (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X)
    (pos : 0 < H Y) : X ∈ G := by
  obtain ⟨sub,sy⟩ := mem_powersetCard.mp hy
  exact completes_superset (G := G) (H := Positives H)
    (fun _ e _ v => p.insert (mem_filter.mp e).2 v) (mem_filter.mpr ⟨mem_univ _,pos⟩) sub
    (by rw [sy,(mem_powersetCard.mp hx).2]; omega)

theorem Obstruction.tail_integral (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    moment r H (label k r G H) (slack k r G H) (xParam k) ≤
      supportMass k r G H + 4/27*(1343/1000)*energy k r G H + 108/1000*xParam k := by
  let c := label k r G H
  let x := xParam k
  let U := slack k r G H
  let u := avgSlack k r G H
  let W := higherSlack k r G H
  have xp : 0 < x := x_pos (by omega)
  have eq : JointAvg r (fun X Y => H Y * U X) = supportMass k r G H := by
    simp only [JointAvg,supportMass,ip,dot,nested,avg_mul_right,U]
  have z : JointAvg r (fun X Y => x * (H Y*reduced c x X Y*U X - H Y*U X)) ≤
      JointAvg r (fun X Y => (4/27*x+83/128*x^2)*reduced c x X Y^4 +
        1/40*W X^2+(2/3*x^2)*diff c X Y^2) := by
    refine JointAvg.mono fun X hx Y hy => tail_pay xp.le (p.range Y).1 (p.range Y).2 ?_
      (p.mean_sign (by omega) (by omega) pop) ?_
    · rcases (p.range Y).1.eq_or_lt with a | b
      · simp [← a]
      exact mul_nonneg b.le (p.localizes (by omega) (by omega) pop ls X
        (p.active (by omega) hx hy b)).1
    unfold reduced W higherSlack U c
    ring
  rw [JointAvg.scale,JointAvg.sub,eq,JointAvg.add,JointAvg.add,JointAvg.scale,
    JointAvg.scale,JointAvg.scale,JointAvg.upper] at z
  rw [show mean r (fun X => W X^2) = ip r W W by simp only [mean,sq,ip,dot]] at z
  change x * (moment r H c U x - supportMass k r G H) ≤ _ at z
  have a := mul_le_mul_of_nonneg_left (p.reduced_bound hk hr pop ls small)
    (show 0 ≤ 4/27*x+83/128*x^2 by positivity)
  have b := p.small_higher hk hr pop
  have d := mul_le_mul_of_nonneg_left (p.deleted_bound hk hr pop ls small) (sq_nonneg x)
  apply le_of_mul_le_mul_left _ xp
  unfold c U W x at *
  linarith only [z,a,b,d,mul_le_mul_of_nonneg_left small (sq_nonneg (xParam k)),
    sq_nonneg (xParam k)]

theorem Obstruction.corner (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    1/16 < energy k r G H := by
  by_contra! h
  linarith only [p.boundary_min hk hr pop ls h,p.mass_bound hk hr pop ls h,
    p.tail_integral hk hr pop ls h,p.energy_pos (by omega) (by omega) pop ls,
    x_pos (by omega : 2 ≤ k)]

theorem corner_certified : CornerInput := fun _ _ hk hr ls _ _ p => p.corner hk hr rfl ls
theorem energy_certified : EnergyInput := by_corner corner_certified
theorem window_of_exterior : ExteriorInput → BoundsInput := gap_windows energy_certified

end Erdos1020.Slice
end
end FileTailClose

/- Erdos1020General/ExteriorFourth.lean -/
section FileExteriorFourth
/-! A fourth moment bound with the exact variance normalization. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {u : Fin n → ℝ} {M : ℝ}

theorem quad_coeff {p j : ℝ} (hj : 3 ≤ j) (hn : 5*j ≤ p) :
    j/p*((j-1)/(p-1))*((p-j)/(p-2))*((p-j-1)/(p-3)) ≤ kap p j ^ 2 := by
  have a : 0 < p := by linarith
  have b : 0 < p-1 := by linarith
  have c : 0 < p-2 := by linarith
  have d : 0 < p-3 := by linarith
  have e : 0 < p-j := by linarith
  have up : (j-1)*p*(p-1) ≤ j*(p-2)*(p-3) := by
    linarith only [mul_nonneg a.le (show 0 ≤ p-4*j-1 by linarith),hj]
  have z : (j-1)*p*(p-1)*(p-j-1) ≤ j*(p-2)*(p-3)*(p-j) := by
    apply mul_le_mul up (by linarith) (by linarith) (by positivity)
  have f : 0 < j := by linarith
  rw [kap]
  field_simp
  linarith only [z]

theorem inclusion_cap (hr : 3 ≤ r) (hn : 5*r ≤ n) :
    let p := inclusionProb n r
    p 2-2*p 3+p 4 ≤ kap n r ^ 2 ∧ p 1-7*p 2+12*p 3-6*p 4 ≤ kap n r := by
  have h : r < n := by omega
  have hj : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hl : 5*(r:ℝ) ≤ n := by exact_mod_cast hn
  have nz : 0 < (n:ℝ) := by linarith
  have a : 0 < (n:ℝ)-1 := by linarith
  have b : 0 < (n:ℝ)-2 := by linarith
  have c : 0 < (n:ℝ)-3 := by linarith
  have two : inclusionProb n r 2 = (r:ℝ)/n*((r-1)/(n-1)) := by
    simpa [inclusionProb_one] using inclusion_step h (show 1 ≤ r by omega)
  have s : inclusionProb n r 1 - inclusionProb n r 2 = kap n r := by
    rw [inclusionProb_one,two,kap]
    field_simp
    ring
  dsimp only
  constructor
  · have e : inclusionProb n r 2-2*inclusionProb n r 3+inclusionProb n r 4 =
        (r:ℝ)/n*((r-1)/(n-1))*((n-r)/(n-2))*((n-r-1)/(n-3)) := by
      rw [inclusion_step h hr,inclusion_step h (by omega : 2 ≤ r),two]
      norm_num
      field_simp
      ring
    rw [e]
    exact quad_coeff hj hl
  have a2 : 0 ≤ inclusionProb n r 2 := by unfold inclusionProb; positivity
  have a4 : 0 ≤ inclusionProb n r 4 := by unfold inclusionProb; positivity
  have cap : (r:ℝ)/n ≤ 1/2 := (div_le_iff₀ nz).mpr (by linarith)
  have u := (inclusion_bound h (by omega : 2 ≤ r)).trans (mul_le_mul_of_nonneg_left cap a2)
  linarith only [u,a4,s]

theorem sharp_fourth (hr : 3 ≤ r) (hn : 5*r ≤ n)
    (zero : ∑ i, u i = 0) (cap : ∀ i, |u i| ≤ M) :
    mean r (fun X => lin u X ^ 4) ≤ 3*(variance r u)^2 + M^2*variance r u := by
  have room : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have t : ∑ i, u i ^ 4 ≤ M^2 * ∑ i, u i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
    rw [sq_abs] at a
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (u i))]
  have e := inclusion_cap hr hn
  have p := mul_le_mul_of_nonneg_right e.1 (sq_nonneg (∑ i, u i ^ 2))
  have z := mul_le_mul_of_nonneg_right e.2 (by positivity : 0 ≤ ∑ i, u i ^ 4)
  have v := mul_le_mul_of_nonneg_left t (kap_pos_nat (by omega : 0 < r) (by omega : r < n)).le
  unfold mean space variance
  rw [lin_fourth room zero,Fintype.card_fin]
  linarith only [p,z,v]

end Erdos1020.Slice.Exterior
end
end FileExteriorFourth

/- Erdos1020General/ExteriorLinear.lean -/
section FileExteriorLinear
/-! A pointwise bound on a link determines a fourth moment bound for
the first projection. We use exactly the same projection as the band. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {f g : Row n → ℝ} {a : ℝ}

theorem gram_eq (hr : 1 ≤ r) (hn : r < n) (f g : Row n → ℝ) :
    linearGram r f g = ip r (linPart r f) g := by
  have room : r < Fintype.card (Fin n) := by simpa
  have v := ((van_rest hr room g).lin_mul (coeff r f)).mean (by decide)
  have e := avg_lin room.le (sum_coeff r f)
  simp only [rest,sub_mul,avg_sub,avg_mul_left,linPart,e,mul_zero,sub_zero] at v
  rw [linearGram,ip,ip,comm _ _ g,comm _ (linPart r f) (linPart r g)]
  exact (sub_eq_zero.mp v).symm

theorem gram_variance (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) :
    linearGram r f f = variance r (coeff r f) := by
  simp only [linearGram,ip,dot,linPart,variance_eq hr hn (sum_coeff r f),mean,sq]

theorem coeff_eq (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) (i : Fin n) :
    coeff r f i = inflation n r * (siteMean r f i - mean r f) := by
  have z : 0 < n := by omega
  have a := inflation_pos hr hn
  have b := kap_pos_nat hr hn
  rw [siteMean,site_eq hr hn,← inflate_kap hr hn]
  field_simp
  ring

theorem inflation_le (hn : r < n) (s : rate n r ≤ 3/29) :
    inflation n r ≤ 32/29 := by
  have lt : (r:ℝ) < n := by exact_mod_cast hn
  rw [rate,Nat.cast_sub hn.le,div_le_iff₀ (by linarith)] at s
  rw [inflation,div_le_iff₀ (by linarith)]
  linarith only [s]

theorem coeff_bound (hr : 1 ≤ r) (hn : r < n) (s : rate n r ≤ 3/29)
    (p : Probability r f) (link : ∀ i, siteMean r f i ≤ 7/3*mean r f) (i : Fin n) :
    |coeff r f i| ≤ 3/2*mean r f := by
  have h := p.mean_range.1
  have a := (siteMean_range p hr hn.le i).1
  have d := link i
  rw [coeff_eq hr hn,abs_mul,abs_of_pos (inflation_pos hr hn)]
  have l : |siteMean r f i - mean r f| ≤ 4/3*mean r f :=
    abs_le.mpr ⟨by linarith only [h,a],by linarith only [d]⟩
  exact (mul_le_mul (inflation_le hn s) l (abs_nonneg _) (by norm_num)).trans
    (by linarith only [h])

theorem centered_square (hr : 3 ≤ r) (hn : 5*r ≤ n) (s : rate n r ≤ 3/29)
    (p : Probability r f) (link : ∀ i, siteMean r f i ≤ 7/3*mean r f) :
    let v := linearGram r f f
    let u := fun X => linPart r f X ^ 2 - v
    ip r u u ≤ 2*v^2 + 9/4*(mean r f)^2*v := by
  have t : 1 ≤ r := by omega
  have l : r < n := by omega
  have b := sharp_fourth hr hn (sum_coeff r f) (coeff_bound t l s p link)
  rw [← gram_variance t l] at b
  let v := linearGram r f f
  let L := linPart r f
  have id : ip r (fun X => L X ^ 2 - v) (fun X => L X ^ 2 - v) =
      mean r (fun X => L X ^ 4) - 2*v*ip r L L + v^2 := by
    have ne : (space r (Fin n)).Nonempty :=
      powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)
    simp only [ip,dot,mean]
    rw [← avg_mul_left,← avg_sub,← avg_const ne (v^2),← avg_add]
    refine avg_congr fun X _ => ?_
    ring
  change mean r (fun X => L X ^ 4) ≤ 3*v^2 + (3/2*mean r f)^2*v at b
  change ip r (fun X => L X ^ 2 - v) (fun X => L X ^ 2 - v) ≤ 2*v^2+9/4*mean r f^2*v
  rw [id,show ip r L L = v from rfl]
  linarith only [b]

end Erdos1020.Slice.Exterior
end
end FileExteriorLinear

/- Erdos1020General/ExteriorSplit.lean -/
section FileExteriorSplit
/-! Pair the favorable parts of both tails with a single fourth moment.
The tangent tests below are the two Cauchy bounds with fixed multipliers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z L : Row n → ℝ} {a : ℝ}

structure Costs (r : ℕ) (W Z : Row n → ℝ) : Prop where
  range : Probability r W
  marked : ∀ X ∈ space r (Fin n), 0 ≤ Z X ∧ Z X ≤ 21/10
  loss : mean r Z ≤ 107/100*mean r W

def split (W Z L : Row n → ℝ) (X : Row n) := if 0 < L X then 5/2 * W X else Z X

theorem split_point {w z l : ℝ} (p : 0 ≤ w) (u : w ≤ 1) (q : 0 ≤ z)
    (v : z ≤ 21/10) (ha : 0 ≤ a) :
    let s := if 0 < l then (5:ℝ)/2*w else z
    s ≤ 5/2*w+z ∧ s*s ≤ 25/4*w+21/10*z ∧
    5*a*(l*w)-3/5*(l*z)-5/2*a^2*w-9/100*z ≤ s*l^2 := by
  dsimp only
  split_ifs with h
  · refine ⟨le_add_of_nonneg_right q,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_right u p,q]
    linarith only [mul_nonneg p (sq_nonneg (l-a)),mul_nonneg h.le q,q]
  have hl := le_of_not_gt h
  refine ⟨le_add_of_nonneg_left (by positivity),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right v q,p]
  linarith only [mul_nonneg q (sq_nonneg (l+3/10)),
    mul_nonpos_of_nonpos_of_nonneg hl (mul_nonneg ha p),mul_nonneg (sq_nonneg a) p]

theorem Costs.split_mean (h : Costs r W Z) (L : Row n → ℝ) :
    mean r (split W Z L) ≤ 357/100*mean r W := by
  have t : mean r (split W Z L) ≤ mean r (fun X => 5/2*W X+Z X) :=
    avg_mono fun X hx => (split_point (l := L X) (h.range X hx).1 (h.range X hx).2
      (h.marked X hx).1 (h.marked X hx).2 zero_le_one).1
  unfold mean at *
  rw [avg_add,avg_mul_left] at t
  have q := h.loss
  unfold mean at q
  linarith only [t,q]

theorem Costs.split_square (h : Costs r W Z) (L : Row n → ℝ) :
    ip r (split W Z L) (split W Z L) ≤ 8497/1000*mean r W := by
  have t : ip r (split W Z L) (split W Z L) ≤ mean r (fun X => 25/4*W X+21/10*Z X) :=
    avg_mono fun X hx => (split_point (l := L X) (h.range X hx).1 (h.range X hx).2
      (h.marked X hx).1 (h.marked X hx).2 zero_le_one).2.1
  have q := h.loss
  unfold mean at *
  rw [avg_add,avg_mul_left,avg_mul_left] at t
  linarith only [t,q]

theorem Costs.split_lower (h : Costs r W Z) (L : Row n → ℝ) (ha : 0 ≤ a) :
    5*a*ip r L W-3/5*ip r L Z-5/2*a^2*mean r W-963/10000*mean r W ≤
      ip r (split W Z L) (fun X => L X ^ 2) := by
  have t : mean r (fun X => 5*a*(L X*W X)-3/5*(L X*Z X)-5/2*a^2*W X-9/100*Z X) ≤
      ip r (split W Z L) (fun X => L X ^ 2) :=
    avg_mono fun X hx => (split_point (l := L X) (h.range X hx).1 (h.range X hx).2
      (h.marked X hx).1 (h.marked X hx).2 ha).2.2
  have q := h.loss
  unfold mean at *
  simp only [avg_sub,avg_mul_left] at t
  unfold ip dot at *
  linarith only [t,q]

theorem ip_cauchy (r : ℕ) (f g : Row n → ℝ) :
    (ip r f g)^2 ≤ ip r f f * ip r g g := by
  have p := nonneg (space r (Fin n)) f
  rcases p.eq_or_lt with e | e
  · unfold ip
    rw [dot_zero _ f g e.symm,← e]
    norm_num
  let a := ip r f f
  let b := ip r f g
  let h := fun X => a*g X-b*f X
  have q : 0 ≤ ip r h h := nonneg _ _
  have t : ip r h h = a^2 * ip r g g - 2*a*b*ip r f g + b^2 * ip r f f := by
    simp only [ip,dot,← avg_mul_left,← avg_add,← avg_sub]
    refine avg_congr fun X _ => ?_
    unfold h
    ring
  apply le_of_mul_le_mul_left _ (show 0 < ip r f f from e)
  unfold a b at t
  linarith only [t,q]

end Erdos1020.Slice.Exterior
end
end FileExteriorSplit

/- Erdos1020General/ExteriorPay.lean -/
section FileExteriorPay
/-! The two rational upper bounds in the exterior comparison. No square
roots or divisions by a variance are needed, even for zero linear part. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z : Row n → ℝ} {a b v w q t d u : ℝ}

structure Price (q t d u : ℝ) : Prop where
  pos : 0 ≤ t
  tan : 0 ≤ (d+3/5)/5
  scale : 2*8497/1000*q ≤ t^2
  lin : t + 357/100*q ≤ d
  endpt : 5/2*((d+3/5)/5)^2+963/10000 + t*(9/16)*q ≤ 3/5*u

theorem first_price : Price (1/25) (825/1000) (968/1000) (61/100) := by
  constructor <;> norm_num

theorem second_price : Price (1/20) (922/1000) (1101/1000) (69/100) := by
  constructor <;> norm_num

theorem Price.root (p : Price q t d u) (hv : 0 ≤ v) (hw : 0 ≤ w) (sw : w ≤ q)
    (test : a^2 ≤ 8497/1000*w * (2*v^2+9/4*w^2*v)) :
    a ≤ t*(v+9/16*w^2) := by
  have g : 2*v^2 + 9/4*w^2*v ≤ 2*(v+9/16*w^2)^2 := by
    linarith only [sq_nonneg (w^2)]
  have l : 2*8497/1000*w ≤ t^2 := by linarith only [sw,p.scale]
  have z : a^2 ≤ (t*(v+9/16*w^2))^2 := by
    linarith only [test,mul_le_mul_of_nonneg_left g hw,
      mul_le_mul_of_nonneg_right l (sq_nonneg (v+9/16*w^2))]
  have pos := p.pos
  exact le_of_sq_le_sq z (by positivity)

theorem Price.pay (p : Price q t d u) (hv : 0 ≤ v) (hw : 0 ≤ w) (sw : w ≤ q)
    (lb : 5*((d+3/5)/5)*v-3/5*b-5/2*((d+3/5)/5)^2*w-963/10000*w ≤ a)
    (ub : a ≤ t*(v+9/16*w^2)+357/100*w*v) : v-b ≤ u*w := by
  have le : t + 357/100*w ≤ d := by linarith only [p.lin,sw]
  linarith only [lb,ub,mul_le_mul_of_nonneg_right le hv,mul_le_mul_of_nonneg_right p.endpt hw,
    mul_le_mul_of_nonneg_left sw (mul_nonneg p.pos hw)]

theorem Costs.linear_bound (h : Costs r W Z) (hr : 3 ≤ r) (hn : 5*r ≤ n)
    (s : rate n r ≤ 3/29) (link : ∀ i, siteMean r W i ≤ 7/3*mean r W)
    (p : Price q t d u) (small : mean r W ≤ q) :
    linearGram r W W - linearGram r W Z ≤ u*mean r W := by
  let L := linPart r W
  let Y := split W Z L
  let v := linearGram r W W
  let w := mean r W
  let R := fun X => L X ^ 2 - v
  have hv : 0 ≤ v := nonneg _ _
  have hw : 0 ≤ w := h.range.mean_range.1
  have sq : ip r R R ≤ 2*v^2+9/4*w^2*v := centered_square hr hn s h.range link
  have test : ip r Y R ^ 2 ≤ 8497/1000*w * (2*v^2+9/4*w^2*v) :=
    (ip_cauchy r Y R).trans (mul_le_mul (h.split_square L) sq (nonneg _ _) (by positivity))
  have b := h.split_lower L p.tan
  have lr := gram_eq (by omega : 1 ≤ r) (by omega : r < n)
  rw [← lr W W,← lr W Z] at b
  apply p.pay hv hw small b
  have e : ip r Y R = ip r Y (fun X => L X ^ 2) - mean r Y*v := by
    simp only [ip,dot,R,mul_sub,avg_sub,mean,avg_mul_right]
  have t' := p.root hv hw small test
  rw [e] at t'
  have cost : mean r Y ≤ 357/100*w := h.split_mean L
  change ip r Y (fun X => L X ^ 2) ≤ t*(v+9/16*w^2)+357/100*w*v
  linarith only [t',mul_le_mul_of_nonneg_right cost hv]

end Erdos1020.Slice.Exterior
end
end FileExteriorPay

/- Erdos1020General/ExteriorBand.lean -/
section FileExteriorBand
/-! Spectral cost of the exterior terms above degree one. The negative
odd eigenvalues are kept, with total allowance 1/196 after scaling. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z : Row n → ℝ} {a c u : ℝ}

theorem rates (hr : 3 ≤ r) (hn : 16*(r-1) ≤ n) :
    5*r ≤ n ∧ rate n r ≤ 3/29 ∧ lo r (n-r) ≤ 1/14 ∧ hi r (n-r) ≤ 1/196 := by
  have b : lo r (n-r) ≤ 1/14 := by
    have d : 0 < n-r-1 := by omega
    rw [lo,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (r-1)*14 ≤ 1*(n-r-1) by omega)
  refine ⟨by omega,?_,b,?_⟩
  · have d : 0 < n-r := by omega
    rw [rate,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show r*29 ≤ 3*(n-r) by omega)
  have e : ((r-2:ℕ):ℝ)/(n-r-2:ℕ) ≤ 1/14 := by
    have d : 0 < n-r-2 := by omega
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (r-2)*14 ≤ 1*(n-r-2) by omega)
  exact (mul_le_mul b e (by positivity) (by norm_num)).trans (by norm_num)

theorem Costs.second (h : Costs r W Z) : cov r Z Z ≤ 9/4 * mean r W := by
  have t : ip r Z Z ≤ 21/10 * mean r Z := by
    rw [mean,← avg_mul_left]
    exact avg_mono fun X hx => mul_le_mul_of_nonneg_right (h.marked X hx).2 (h.marked X hx).1
  unfold cov
  linarith only [t,h.loss,sq_nonneg (mean r Z),h.range.mean_range.1]

theorem Costs.residual (h : Costs r W Z) (hr : 3 ≤ r) (hn : 16*(r-1) ≤ n) :
    ip r (D r W) W ≤ linearGram r W W + 1/196 * mean r W ∧
    linearGram r W Z - 3/28 * mean r W ≤ ip r (D r W) Z := by
  obtain ⟨size,_,l,rh⟩ := rates hr hn
  have room : 2*r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have p := projected_fin hr (by omega) W
  have v := h.range.mean_range.1
  obtain ⟨p0,p1⟩ := linear_size (by omega : 1 ≤ r) (by omega : r < n) W
  have g : cov r W W - linearGram r W W ≤ mean r W := by
    linarith only [h.range.variance_bound,p0,sq_nonneg (mean r W)]
  constructor
  · have ub := mul_le_mul rh g (sub_nonneg.mpr p1) (by norm_num)
    linarith only [ub,p.2.1]
  have z : ip r (rest r Z) (rest r Z) ≤ 9/4 * mean r W := by
    rw [rest_pair (by omega) (by omega)]
    exact (sub_le_self _ (linear_size (by omega) (by omega) Z).1).trans h.second
  have d : ip r (Drest r W) (Drest r W) ≤ 1/196 * mean r W := by
    rw [second_pair (by omega) room]
    refine (p.square_bound (hi_le_lo hr (by omega))).trans ?_
    have ls : lo r (n-r)^2 ≤ 1/196 :=
      (pow_le_pow_left₀ (lo_nonneg _ _) l 2).trans (by norm_num)
    exact mul_le_mul ls g (sub_nonneg.mpr p1) (by norm_num)
  have q := (ip_cauchy r (Drest r W) (rest r Z)).trans
    (mul_le_mul d z (nonneg _ _) (by positivity))
  rw [first_pair (by omega) room] at q
  have t : linearGram r W Z - ip r (D r W) Z ≤ 3/28 * mean r W :=
    le_of_sq_le_sq (by linarith only [q]) (by positivity)
  linarith only [t]

theorem Costs.band (h : Costs r W Z) (hr : 3 ≤ r) (hn : 16*(r-1) ≤ n)
    (cl : 0 ≤ c) (cu : c ≤ 1) (pos : 0 < mean r W)
    (linBound : linearGram r W W - linearGram r W Z ≤ u*mean r W)
    (off : ∀ X ∈ space r (Fin n), 0 < W X → a+c*K r univ W X ≤ K r univ Z X) :
    a+c*mean r W-mean r Z ≤ rate n r * (u+11/98) := by
  have test : a * mean r W + c*ip r (K r univ W) W ≤ ip r (K r univ Z) W := by
    simp only [mean,ip,dot,← avg_mul_left,← avg_add]
    refine avg_mono fun X hx => ?_
    rcases (h.range X hx).1.eq_or_lt with hz | hp
    · simp [← hz]
    linarith only [mul_le_mul_of_nonneg_right (off X hx hp) hp.le]
  have sw : ip r (K r univ Z) W = ip r (K r univ W) Z := by
    exact dotK univ r r Z W
  rw [sw] at test
  have p := D_pair (by omega : 2 ≤ r) (by omega : r < n) W Z
  obtain ⟨l,m⟩ := h.residual hr hn
  have top : c*ip r (D r W) W ≤ linearGram r W W + 1/196 * mean r W :=
    (mul_le_mul_of_nonneg_left l cl).trans
      (mul_le_of_le_one_left (add_nonneg (nonneg _ _) (by positivity)) cu)
  have hp := rate_pos (by omega : 2 ≤ r) (by omega : r < n)
  apply le_of_mul_le_mul_right _ pos
  linarith only [test,p,mul_le_mul_of_nonneg_left top hp.le,
    mul_le_mul_of_nonneg_left m hp.le,mul_le_mul_of_nonneg_left linBound hp.le,
    congrArg (c * ·) (D_pair (by omega : 2 ≤ r) (by omega : r < n) W W)]

end Erdos1020.Slice.Exterior
end
end FileExteriorBand

/- Erdos1020General/ExteriorSqueeze.lean -/
section FileExteriorSqueeze
/-! Any pair with the exterior link and off-row estimates has uniformly
positive exterior mass. The population is the exterior population. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {W Z : Row n → ℝ} {a c q t d u b : ℝ}

structure Model (r : ℕ) (W Z : Row n → ℝ) (a c : ℝ) : Prop extends Costs r W Z where
  room : 16*(r-1) ≤ n
  coeff : 0 ≤ c ∧ c ≤ 1
  pos : 0 < mean r W
  link : ∀ i, siteMean r W i ≤ 7/3*mean r W
  localTest : ∀ X ∈ space r (Fin n), 0 < W X → a+c*K r univ W X ≤ K r univ Z X
  credit : mean r Z ≤ (c+a*50/27)*mean r W
  scale : rate n r * ((1-1/(15*((r:ℝ)-1)))*(1-23/(50*(r:ℝ)))) ≤ a

theorem Model.test (h : Model r W Z a c) (hr : 3 ≤ r) (p : Price q t d u)
    (pq : 0 ≤ 1-50/27*q) (pb : 0 ≤ b) (hb : rate n r * b ≤ a)
    (cost : u+11/98 < b*(1-50/27*q)) : q < mean r W := by
  by_contra! small
  have bnd := rates hr h.room
  have v := h.linear_bound hr bnd.1 bnd.2.1 h.link p small
  have y := h.band hr h.room h.coeff.1 h.coeff.2 h.pos v h.localTest
  have pos := rate_pos (by omega : 2 ≤ r) (show r < n by have := bnd.1; omega)
  have ap := (mul_nonneg pos.le pb).trans hb
  linarith only [y,h.credit,mul_le_mul_of_nonneg_right hb pq,
    mul_lt_mul_of_pos_left cost pos,mul_le_mul_of_nonneg_left small ap]

theorem scale_lower {r₀ : ℕ} (hr : 3 ≤ r₀) (rr : r₀ ≤ r) :
    (1-1/(15*((r₀:ℝ)-1)))*(1-23/(50*(r₀:ℝ))) ≤
      (1-1/(15*((r:ℝ)-1)))*(1-23/(50*(r:ℝ))) := by
  have h : (3:ℝ) ≤ r₀ := by exact_mod_cast hr
  have j : (r₀:ℝ) ≤ r := by exact_mod_cast rr
  have g : 0 < 15*((r₀:ℝ)-1) := by linarith
  have e : 0 < 50*(r₀:ℝ) := by linarith
  have l := sub_le_sub_left (one_div_le_one_div_of_le g
    (by linarith : 15*((r₀:ℝ)-1) ≤ 15*((r:ℝ)-1))) 1
  have m := sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 23)
    e (by linarith : 50*(r₀:ℝ) ≤ 50*(r:ℝ))) 1
  exact mul_le_mul l m (sub_nonneg.mpr ((div_le_iff₀ e).mpr (by linarith)))
    ((sub_nonneg.mpr ((div_le_iff₀ g).mpr (by linarith))).trans l)

theorem Model.floor (h : Model r W Z a c) (hr : 3 ≤ r) : 1/25 < mean r W := by
  have lb := (mul_le_mul_of_nonneg_left (scale_lower (by decide : 3 ≤ 3) hr)
    (by unfold rate; positivity : 0 ≤ rate n r)).trans h.scale
  exact h.test hr first_price (by norm_num) (by norm_num) lb (by norm_num)

theorem Model.strong (h : Model r W Z a c) (hr : 5 ≤ r) : 1/20 < mean r W := by
  have lb := (mul_le_mul_of_nonneg_left (scale_lower (by decide : 3 ≤ 5) hr)
    (by unfold rate; positivity : 0 ≤ rate n r)).trans h.scale
  exact h.test (by omega) second_price (by norm_num) (by norm_num) lb (by norm_num)

end Erdos1020.Slice.Exterior
end
end FileExteriorSqueeze

/- Erdos1020General/TraceLaw.lean -/
section FileTraceLaw
/-! Conditional means for a given number of marks. The sampling weights
use an exterior population p. The row on which we evaluate the lifted
function may be smaller, which is essential in the disjoint test. -/

open Finset EMC Erdos1020.K5M2
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n p s r i m : ℕ} {M T : Row n}

def chance (s m p i : ℕ) :=
  ((m.choose i:ℝ) * (p.choose (s-i):ℝ))/(m+p).choose s

def avoid (s m p : ℕ) := (p.choose s:ℝ)/(m+p).choose s

def block (s i : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) :=
  avg (layer i M) fun J => avg (layer (s-i) T) fun Y => f (J ∪ Y)

def hits (s p : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) :=
  ∑ i ∈ Icc 1 (min s M.card), chance s M.card p i*block s i M f T

theorem chance_nn (s m p i : ℕ) : 0 ≤ chance s m p i := by
  unfold chance
  positivity

theorem avg_swap {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → ℝ) :
    (avg A fun x => avg B (f x)) = avg B (fun y => avg A fun x => f x y) := by
  simp only [avg,← sum_div,div_div]
  rw [sum_comm,mul_comm]

theorem block_marginal (hs : s ≤ r) (ht : r ≤ T.card) (M : Row n) (i : ℕ)
    (f : Row n → ℝ) : avg (layer r T) (block s i M f) = block s i M f T := by
  unfold block
  rw [avg_swap]
  exact avg_congr fun J _ => avg_inc_marginal ht (show s-i ≤ r by omega) (fun Y => f (J ∪ Y))

theorem hits_marginal (hs : s ≤ r) (ht : r ≤ T.card) (p : ℕ)
    (M : Row n) (f : Row n → ℝ) :
    avg (layer r T) (hits s p M f) = hits s p M f T := by
  unfold hits
  rw [avg_sum_fn]
  exact sum_congr rfl fun i _ => by rw [avg_mul_left,block_marginal hs ht]

theorem sum_block (M T : Row n) (s i : ℕ) (f : Row n → ℝ) :
    (∑ J ∈ layer i M, if J.card ≤ s then ∑ Y ∈ layer (s-J.card) T, f (J ∪ Y) else 0) =
      if i ≤ s then (M.card.choose i:ℝ)*(T.card.choose (s-i):ℝ)*block s i M f T else 0 := by
  by_cases hi : i ≤ s
  · rw [ite_eq_left hi,block,← card_powersetCard,← card_powersetCard,mul_comm
      ((M.powersetCard i).card:ℝ),mul_assoc,← sum_eq_card_mul_avg, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [(mem_powersetCard.mp hJ).2,ite_eq_left hi,sum_eq_card_mul_avg]
  rw [ite_eq_right hi]
  exact sum_eq_zero fun J hJ => by rw [(mem_powersetCard.mp hJ).2,ite_eq_right hi]

theorem sampling (hd : Disjoint M T) (s : ℕ) (f : Row n → ℝ) :
    avg (layer s (M ∪ T)) f =
      avoid s M.card T.card * avg (layer s T) f + hits s T.card M f T := by
  rw [avg,card_powersetCard,card_union_of_disjoint hd,sum_layer_union hd,
    ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 0 M.card)
    (fun J hJ => mem_Icc.mpr ⟨Nat.zero_le _,card_le_card (mem_powerset.mp hJ)⟩)]
  simp only [← powersetCard_eq_filter]
  simp_rw [← show ∀ i, layer i M = M.powersetCard i from fun _ => rfl]
  simp_rw [sum_block]
  rw [← sum_filter]
  have z : ((Icc 0 M.card).filter fun i => i ≤ s) =
      insert 0 (Icc 1 (min s M.card)) := by ext i; simp; omega
  rw [z,sum_insert (by simp),add_div,sum_div]
  congr 1
  · simp [avoid,block,layer,powersetCard_zero,avg]
    ring
  exact sum_congr rfl fun i _ => by rw [chance,div_mul_eq_mul_div]

theorem total (hd : Disjoint M T) (hs : s ≤ T.card) :
    (∑ i ∈ Icc 1 (min s M.card), chance s M.card T.card i) = 1-avoid s M.card T.card := by
  have a := sampling hd s (fun _ => 1)
  have size := card_le_card (subset_union_right (s₁ := M) (s₂ := T))
  rw [avg_const (powersetCard_nonempty.mpr (hs.trans size)),
    avg_const (powersetCard_nonempty.mpr hs),mul_one] at a
  rw [eq_sub_iff_add_eq,add_comm]
  refine Eq.trans ?_ a.symm
  unfold hits
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h := le_min_iff.mp (mem_Icc.mp hi).2
  rw [block,avg_const (powersetCard_nonempty.mpr (show s-i ≤ T.card by omega)),
    avg_const (powersetCard_nonempty.mpr h.2),mul_one]

end Erdos1020.Slice.Traces
end
end FileTraceLaw

/- Erdos1020General/TraceOrder.lean -/
section FileTraceOrder
/-! Conditional on at least one mark, removing exterior labels decreases
the expected failure when the failure profile is decreasing. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s p q i j m : ℕ} {M T : Row n}

theorem binom_order (h : p ≤ q) (e : i ≤ j) :
    p.choose j * q.choose i ≤ p.choose i * q.choose j := by
  apply (Nat.mul_le_mul_right_iff (Nat.choose_pos e)).mp
  calc
    _ = p.choose i * q.choose i * (p-i).choose (j-i) := by
      rw [mul_right_comm,Nat.choose_mul e]; ring
    _ ≤ p.choose i * q.choose i * (q-i).choose (j-i) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right h i))
    _ = _ := by rw [mul_assoc (p.choose i),← Nat.choose_mul e]; ring

theorem chance_order (h : p ≤ q) (s m : ℕ) (e : i ≤ j) :
    chance s m p i * chance s m q j ≤ chance s m q i * chance s m p j := by
  have t : (p.choose (s-i):ℝ) * q.choose (s-j) ≤ q.choose (s-i) * (p.choose (s-j):ℝ) := by
    rw [mul_comm (q.choose (s-i):ℝ)]
    exact_mod_cast binom_order h (Nat.sub_le_sub_left e s)
  unfold chance
  rw [div_mul_div_comm,div_mul_div_comm,mul_comm ((m+q).choose s:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left t (by positivity :
    0 ≤ (m.choose i:ℝ)*m.choose j)]

theorem opposite (I : Finset ℕ) (a b f : ℕ → ℝ)
    (ord : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → a i*b j ≤ b i*a j)
    (dec : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → f j ≤ f i) :
    (∑ i ∈ I, a i*f i)*(∑ j ∈ I, b j) ≤ (∑ i ∈ I, b i*f i)*(∑ j ∈ I, a j) := by
  have pair (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      a i*f i*b j + b i*(a j*f j) ≤ b i*f i*a j + a i*(b j*f j) := by
    rcases le_total i j with u | u
    · linarith only [mul_nonneg (sub_nonneg.mpr (ord i hi j hj u))
        (sub_nonneg.mpr (dec i hi j hj u))]
    linarith only [mul_nonneg (sub_nonneg.mpr (ord j hj i hi u))
      (sub_nonneg.mpr (dec j hj i hi u))]
  have t := sum_le_sum (s := I) fun i hi => sum_le_sum (s := I) fun j hj => pair i hi j hj
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at t
  linarith only [t]

theorem hits_order (hp : s ≤ p) (hq : p ≤ T.card) (hd : Disjoint M T)
    (f : Row n → ℝ)
    (dec : ∀ i ∈ Icc 1 (min s M.card), ∀ j ∈ Icc 1 (min s M.card), i ≤ j →
      block s j M f T ≤ block s i M f T) :
    hits s p M f T * (1-avoid s M.card T.card) ≤
      hits s T.card M f T * (1-avoid s M.card p) := by
  obtain ⟨U,mem⟩ := powersetCard_nonempty.mpr hq
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp mem
  have t := total (hd.mono_right sub) (show s ≤ U.card by omega)
  rw [sz] at t
  rw [← total hd (hp.trans hq),← t]
  exact opposite _ _ _ (fun j => block s j M f T)
    (fun _ _ _ _ h => chance_order hq s M.card h) dec

end Erdos1020.Slice.Traces
end
end FileTraceOrder

/- Erdos1020General/TraceShift.lean -/
section FileTraceShift
/-! Move an exterior point to the marked set. Nested averaging proves
monotonicity of all the conditional failure densities. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s p i j : ℕ} {M T A B X Y : Row n} {f : Row n → ℝ}

def Earlier (M T : Row n) := ∀ i ∈ M, ∀ j ∈ T, i < j

theorem Earlier.disjoint (h : Earlier M T) : Disjoint M T :=
  disjoint_left.mpr fun i hi ht => (lt_irrefl i) (h i hi i ht)

theorem one_more (sub : A ⊆ B) (size : B.card = A.card+1) :
    ∃ i ∈ B, i ∉ A ∧ insert i A = B := by
  have ne : ¬ B ⊆ A := fun v => by have := card_le_card v; omega
  obtain ⟨i,hi,off⟩ := not_subset.mp ne
  exact ⟨i,hi,off,eq_of_subset_of_card_le (insert_subset hi sub)
    (by rw [card_insert_of_notMem off,size])⟩

theorem exchange (h : Earlier M T) (dec : Decreasing f)
    (bm : B ⊆ M) (xt : X ⊆ T) (ab : A ⊆ B) (yx : Y ⊆ X)
    (sb : B.card = A.card+1) (sx : X.card = Y.card+1) :
    f (A ∪ X) ≤ f (B ∪ Y) := by
  obtain ⟨u,hu,ua,rfl⟩ := one_more ab sb
  obtain ⟨v,hv,vy,rfl⟩ := one_more yx sx
  have ux : u ∉ insert v Y := fun t => disjoint_left.mp h.disjoint (bm hu) (xt t)
  have va : v ∉ A := fun t =>
    disjoint_left.mp h.disjoint (bm (mem_insert_of_mem t)) (xt hv)
  have e := dec (A ∪ insert v Y) u v (h u (bm hu) v (xt hv))
    (mem_union_right _ hv) (fun t => (mem_union.mp t).elim ua ux)
  have t : (A ∪ insert v Y).erase v = A ∪ Y := by
    rw [union_insert,erase_insert (by simp [va,vy])]
  rwa [t,← insert_union] at e

theorem block_next (h : Earlier M T) (dec : Decreasing f) (ht : s ≤ T.card)
    (hi : i+1 ≤ s) (hm : i+1 ≤ M.card) :
    block s (i+1) M (fun X => 1-f X) T ≤ block s i M (fun X => 1-f X) T := by
  unfold block
  rw [← avg_inc_marginal hm (Nat.le_succ i)
    (fun A => avg (layer (s-i) T) fun X => 1 - f (A ∪ X))]
  refine avg_mono fun B hb => ?_
  obtain ⟨bm,sb⟩ := mem_powersetCard.mp hb
  have ne : (layer i B).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (avg (layer (s-(i+1)) T) _)]
  refine avg_mono fun A ha => ?_
  obtain ⟨ab,sa⟩ := mem_powersetCard.mp ha
  rw [← avg_inc_marginal (show s-i ≤ T.card by omega) (show s-(i+1) ≤ s-i by omega)]
  refine avg_mono fun X hx => ?_
  obtain ⟨xt,sx⟩ := mem_powersetCard.mp hx
  have ne' : (layer (s-(i+1)) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne' (1-f (A ∪ X))]
  refine avg_mono fun Y hy => sub_le_sub_left ?_ 1
  obtain ⟨yx,sy⟩ := mem_powersetCard.mp hy
  exact exchange h dec bm xt ab yx (by omega) (by omega)

theorem monotone_failure (h : Earlier M T) (dec : Decreasing f) (ht : s ≤ T.card)
    (e : i ≤ j) (hj : j ≤ min s M.card) :
    block s j M (fun X => 1-f X) T ≤ block s i M (fun X => 1-f X) T := by
  induction j,e using Nat.le_induction with
  | base => exact le_rfl
  | succ a _ ih => exact (block_next h dec ht (by omega) (by omega : a+1 ≤ M.card)).trans (ih (by omega))

theorem shift_loss (h : Earlier M T) (dec : Decreasing f) (hs : s ≤ p) (hp : p ≤ T.card) :
    hits s p M (fun X => 1-f X) T * (1-avoid s M.card T.card) ≤
      hits s T.card M (fun X => 1-f X) T * (1-avoid s M.card p) :=
  hits_order hs hp h.disjoint _ fun _ _ _ hj e =>
    monotone_failure h dec (hs.trans hp) e (mem_Icc.mp hj).2

end Erdos1020.Slice.Traces
end
end FileTraceShift

/- Erdos1020General/TraceLoss.lean -/
section FileTraceLoss
/-! The failure function evaluated on exterior rows, before and after
deleting one of these rows. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s p i r : ℕ} {M T : Row n} {f : Row n → ℝ}

def loss (s p : ℕ) (M : Row n) (f : Row n → ℝ) :=
  hits s p M (fun X => 1-f X)

theorem block_range (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (M T : Row n) (s i : ℕ) :
    0 ≤ block s i M (fun X => 1-f X) T ∧ block s i M (fun X => 1-f X) T ≤ 1 :=
  avg_range fun A _ => avg_range fun B _ =>
    ⟨sub_nonneg.mpr (h (A ∪ B)).2,sub_le_self _ (h (A ∪ B)).1⟩

theorem loss_nn (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (M T : Row n) (s p : ℕ) :
    0 ≤ loss s p M f T := by
  unfold loss hits
  exact sum_nonneg fun i _ => mul_nonneg (chance_nn _ _ _ _) (block_range h M T s i).1

theorem loss_cap (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hd : Disjoint M T)
    (hs : s ≤ p) (hp : p ≤ T.card) (X : Row n) :
    loss s p M f X ≤ 1-avoid s M.card p := by
  obtain ⟨U,hu⟩ := powersetCard_nonempty.mpr hp
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
  have t := total (hd.mono_right sub) (show s ≤ U.card by omega)
  rw [sz] at t
  rw [← t,loss,hits]
  exact sum_le_sum fun i _ =>
    mul_le_of_le_one_right (chance_nn _ _ _ _) (block_range h M X s i).2

theorem singleton_cost (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hm : 1 ≤ M.card)
    (hs : 1 ≤ s) (T : Row n) :
    chance s M.card T.card 1*block s 1 M (fun X => 1-f X) T ≤ loss s T.card M f T :=
  single_le_sum (f := fun i => chance s M.card T.card i * block s i M (fun X => 1-f X) T)
    (fun i _ => mul_nonneg (chance_nn _ _ _ _) (block_range h M T s i).1)
    (mem_Icc.mpr ⟨le_rfl,le_min hs hm⟩)

theorem loss_eq (hd : Disjoint M T) (hs : s ≤ T.card) (f : Row n → ℝ) :
    loss s T.card M f T = (1-avoid s M.card T.card) +
      avoid s M.card T.card * avg (layer s T) f - avg (layer s (M ∪ T)) f := by
  have a := sampling hd s (fun X => 1-f X)
  have size := card_le_card (subset_union_right (s₁ := M) (s₂ := T))
  rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr (hs.trans size)),
    avg_const (powersetCard_nonempty.mpr hs)] at a
  unfold loss
  linarith only [a]

theorem off_loss (hd : Disjoint M T) {X : Row n} (hx : X ∈ layer r T)
    (hs : s ≤ r) (ht : 2*r ≤ T.card) (f : Row n → ℝ) :
    K r T (loss s (T.card-r) M f) X =
      1-avoid s M.card (T.card-r) + avoid s M.card (T.card-r)*K s T f X -
        K s (M ∪ T) f X := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have size : (T \ X).card = T.card-r := by rw [card_sdiff_of_subset sub,sz]
  have e : (M ∪ T) \ X = M ∪ (T \ X) := by
    rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (hd.mono_right sub)]
  have l := loss_eq (hd.mono_right (show T \ X ⊆ T from sdiff_subset))
    (s := s) (by omega) f
  rw [size] at l
  unfold K
  rw [e,loss,hits_marginal hs (show r ≤ (T \ X).card by omega)]
  exact l

end Erdos1020.Slice.Traces
end
end FileTraceLoss

/- Erdos1020General/TraceFrame.lean -/
section FileTraceFrame
/-! The first m marks and the (m+1)(r-1) remaining ordinary labels. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n}

structure Frame (m r : ℕ) (M T : Row n) : Prop where
  hm : 2 ≤ m
  hr : 3 ≤ r
  order : Earlier M T
  all : M ∪ T = univ
  size : M.card = m
  pop : T.card = (m+1)*(r-1)

theorem Frame.total (p : Frame m r M T) : M.card+T.card = (m+1)*r-1 := by
  have a := p.hr
  rw [p.size,p.pop,Nat.mul_sub,Nat.mul_one]
  have z := Nat.mul_le_mul_left (m+1) (show 1 ≤ r by omega)
  rw [Nat.mul_one] at z
  omega

theorem Frame.ground (p : Frame m r M T) : n = (m+1)*r-1 := by
  rw [← p.total,← card_union_of_disjoint p.order.disjoint,p.all,card_univ,Fintype.card_fin]

theorem Frame.room (p : Frame m r M T) : 2*r ≤ T.card := by
  have a := p.hr
  have h := p.hm
  rw [p.pop]
  exact (show 2*r ≤ 3*(r-1) by omega).trans
    (Nat.mul_le_mul_right _ (show 3 ≤ m+1 by omega))

theorem Frame.after (p : Frame m r M T) :
    T.card-r+1 = m*(r-1) ∧ M.card+(T.card-r) = m*r-1 := by
  have a := p.hr
  have t := p.total
  rw [Nat.succ_mul] at t
  have v := p.pop
  rw [Nat.succ_mul] at v
  have u := p.room
  omega

def marks (n m : ℕ) := (ext n (m+1))ᶜ

theorem initial (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    Frame m r (marks n m) (ext n (m+1)) := by
  have h := Nat.mul_le_mul_left (m+1) hr
  have room : m < n := by omega
  have e : marks n m = Iio (⟨m,room⟩ : Fin n) := by
    ext i
    simp [marks,ext,Fin.lt_def]
  have a : (marks n m).card = m := by rw [e,Fin.card_Iio]
  have u : marks n m ∪ ext n (m+1) = univ := by
    ext i
    simp only [marks,mem_union,mem_compl,mem_univ]
    tauto
  have ord : Earlier (marks n m) (ext n (m+1)) := by
    rw [e]
    intro i hi j hj
    exact (mem_Iio.mp hi).trans_le (show (⟨m,room⟩ : Fin n) ≤ j by
      simpa [ext,Fin.le_def] using (mem_filter.mp hj).2)
  refine ⟨hm,hr,ord,u,a,?_⟩
  have v := congrArg Finset.card u
  rw [card_union_of_disjoint ord.disjoint,a,card_univ,Fintype.card_fin] at v
  rw [Nat.mul_sub,Nat.mul_one]
  omega

def lowerFail (k r : ℕ) := 1-target k r

theorem lower_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowerFail m r = (((m*r-1)-(m-1)).choose (r-1):ℝ)/(m*r-1).choose (r-1) := by
  rw [lowerFail,target_eq hm hr rfl,sub_sub_cancel,ChordCut.avoidance]
  push_cast
  rfl

theorem fail_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    failure m r = (1-1/(r:ℝ))*lowerFail m r := by
  unfold lowerFail
  have a := failure_ratio hm hr
  unfold eMin at a
  linarith only [a]

theorem Frame.old (p : Frame m r M T) :
    avoid r M.card T.card = failure (m+1) r ∧
    avoid (r-1) M.card T.card = lowerFail (m+1) r := by
  have h := p.hm
  have t := p.hr
  rw [lower_eq (by omega) (by omega),failure,← p.total,Nat.add_sub_cancel,
    ← p.size,Nat.add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

end Erdos1020.Slice.Traces
end
end FileTraceFrame

/- Erdos1020General/TraceChance.lean -/
section FileTraceChance
/-! Exterior and singleton sampling probabilities before and after the
exterior row is removed. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r s q : ℕ} {M T : Row n}

theorem reduce_pop (hs : s ≤ q+1) :
    (q.choose s:ℝ) = (1-(s:ℝ)/((q:ℝ)+1))*(q+1).choose s := by
  have eq : (q.choose s:ℝ)*((q:ℝ)+1) = ((q+1).choose s:ℝ)*((q:ℝ)+1-s) := by
    have a := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq q s)
    simpa [Nat.cast_sub hs] using a
  field_simp
  linarith only [eq]

theorem Frame.before (p : Frame m r M T) :
    ((T.card-r+1).choose r:ℝ)/(m*r-1).choose r = failure m r ∧
    ((T.card-r+1).choose (r-1):ℝ)/(m*r-1).choose (r-1) = lowerFail m r := by
  have h := p.hm
  have t := p.hr
  have u := p.after
  have e : T.card-r+1 = m*r-1-(m-1) := by
    have a := p.size
    omega
  rw [failure,lower_eq (by omega) (by omega),e]
  exact ⟨rfl,rfl⟩

theorem Frame.after_real (p : Frame m r M T) :
    ((T.card-r:ℕ):ℝ)+1 = (m:ℝ)*(r-1) := by
  have h := p.hr
  have t := congrArg (fun z : ℕ => (z:ℝ)) p.after.1
  simpa [Nat.cast_sub (show 1 ≤ r by omega)] using t

theorem Frame.fresh (p : Frame m r M T) :
    avoid r M.card (T.card-r) = (1-1/(r:ℝ)-xParam m)*lowerFail m r ∧
    avoid (r-1) M.card (T.card-r) = (1-xParam m)*lowerFail m r := by
  have h := p.hm
  have t := p.hr
  have room := p.room
  have rp : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have a := p.before.1
  rw [fail_eq (by omega) (by omega)] at a
  unfold avoid xParam
  rw [p.after.2,reduce_pop (show r ≤ T.card-r+1 by omega),
    reduce_pop (show r-1 ≤ T.card-r+1 by omega),p.after_real,mul_div_assoc,mul_div_assoc,
    p.before.2,a,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  constructor <;> field_simp

theorem singleton_ratio (hs : 1 ≤ s) (hq : s ≤ q) (m : ℕ) :
    chance s m q 1 = ((m:ℝ)*s/((q:ℝ)-s+1))*avoid s m q := by
  have t : (q.choose s:ℝ)*s = (q.choose (s-1):ℝ)*((q:ℝ)-s+1) := by
    have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq q (s-1))
    rw [Nat.sub_add_cancel hs,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show s-1 ≤ q by omega),
      Nat.cast_sub hs,Nat.cast_one] at e
    rw [sub_sub_eq_add_sub,add_sub_right_comm] at e
    exact e
  have a : 0 < (q:ℝ)-s+1 := by linarith only [show (s:ℝ) ≤ q by exact_mod_cast hq]
  rw [chance,Nat.choose_one_right,avoid,← mul_div_assoc]
  congr 1
  field_simp
  linarith only [congrArg ((m:ℝ) * ·) t]

def retention (m r : ℕ) := (m:ℝ)*(r-1)/((m:ℝ)*(r-1)+1)

theorem Frame.singles (p : Frame m r M T) :
    chance r M.card T.card 1 = lowerFail (m+1) r ∧
    chance (r-1) M.card T.card 1 = retention m r * lowerFail (m+1) r := by
  have h := p.hm
  have t := p.hr
  have a := p.room
  have rp : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have e := p.after_real
  rw [Nat.cast_sub (show r ≤ T.card by omega)] at e
  rw [singleton_ratio (by omega) (by omega),singleton_ratio (by omega) (by omega),
    p.old.1,p.old.2,fail_eq (by omega) (by omega),e,Nat.cast_sub (show 1 ≤ r by omega),
    Nat.cast_one,p.size,retention,show (T.card:ℝ)-(r-1)+1=(m:ℝ)*(r-1)+1 by linarith only [e]]
  refine ⟨?_,rfl⟩
  field_simp

end Erdos1020.Slice.Traces
end
end FileTraceChance

/- Erdos1020General/TraceMonotone.lean -/
section FileTraceMonotone
/-! Monotonicity and the rank limit for the lower avoidance probability. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {m r s i : ℕ}

theorem lower_pos (hm : 2 ≤ m) (hr : 2 ≤ r) : 0 < lowerFail m r := by
  unfold lowerFail
  linarith only [star_quarter hm hr]

theorem lower_lt (hm : 2 ≤ m) (hr : 2 ≤ r) : lowerFail m r < 1 :=
  sub_lt_self _ (target_pos hm hr)

theorem weight_lower (hm : 2 ≤ m) (hr : 2 ≤ r) : lowWeight m r ≤ lowerFail m r := by
  have pos := add_pos (target_pos hm hr) (failure_pos hm hr)
  have f := lower_pos hm hr
  have a : failure m r ≤ lowerFail m r := by
    rw [fail_eq hm hr]
    exact mul_le_of_le_one_left f.le (sub_le_self _ (by positivity))
  rw [lowWeight,div_le_iff₀ pos]
  have z := mul_le_mul_of_nonneg_right a (target_pos hm hr).le
  unfold lowerFail at *
  linarith only [z]

theorem lower_third (hm : 2 ≤ m) (hr : 2 ≤ r) : 1/3 ≤ lowerFail m r :=
  (Weights.third hm hr).trans (weight_lower hm hr)

theorem lower_drop (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowerFail (m+1) r ≤ lowerFail m r := by
  have b := Weights.ratio_low hm hr
  have z : 1 ≤ failure m r / failure (m+1) r :=
    le_of_sub_nonneg ((by positivity : 0 ≤ 1/(2*(m:ℝ)*(m+1))).trans b)
  rw [le_div_iff₀ (failure_pos (by omega) hr),one_mul,fail_eq hm hr,fail_eq (by omega) hr] at z
  exact le_of_mul_le_mul_left z
    (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using (show (1:ℝ) < r by exact_mod_cast (show 1 < r by omega)))))

def factor (m r i : ℕ) := (((m:ℝ)+1)*r-1-i)/((m:ℝ)*r-i)

theorem inv_lower (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/lowerFail (m+1) r = ∏ i ∈ range m, factor m r i := by
  have size : m+(r-1) ≤ (m+1)*r-1 := by
    have := Nat.mul_le_mul_left m hr
    rw [Nat.succ_mul]
    omega
  rw [lower_eq (by omega) hr,div_div_eq_mul_div,one_mul,Nat.add_sub_cancel,
    Weights.exchange size,Weights.desc]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have b : (m+1)*r-1-(r-1) = m*r := by rw [Nat.succ_mul]; omega
  rw [b,Nat.cast_sub (show i ≤ (m+1)*r-1 by omega),Nat.cast_sub (show i ≤ m*r by omega),
    Nat.cast_sub (show 1 ≤ (m+1)*r by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_mul,factor]

theorem factor_den (hr : 2 ≤ r) (hi : i < m) : 0 < (m:ℝ)*r-i := by
  have p := Nat.mul_le_mul_left m hr
  exact sub_pos.mpr (by exact_mod_cast (show i < m*r by omega))

theorem factor_pos (hr : 2 ≤ r) (hi : i < m) : 0 ≤ factor m r i := by
  unfold factor
  exact div_nonneg (by linarith only [factor_den hr hi,show (2:ℝ) ≤ r by exact_mod_cast hr])
    (factor_den hr hi).le

theorem lower_mono (hm : 2 ≤ m) (hr : 2 ≤ r) (h : r ≤ s) :
    lowerFail m s ≤ lowerFail m r := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have t := hr.trans h
  rw [← one_div_le_one_div (lower_pos hm hr) (lower_pos hm t),
    inv_lower (by omega) hr,inv_lower (by omega) t]
  refine prod_le_prod₀ (fun i hi => factor_pos hr (mem_range.mp hi)) ?_
  intro i hi
  have ik := mem_range.mp hi
  rw [factor,factor,div_le_div_iff₀ (factor_den hr ik) (factor_den t ik)]
  linarith only [mul_nonneg (sub_nonneg.mpr (show (r:ℝ) ≤ s by exact_mod_cast h))
    (sub_nonneg.mpr (show (i:ℝ) ≤ m by exact_mod_cast ik.le))]

theorem lower_limit (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/Weights.power m ≤ lowerFail (m+1) r := by
  have h := lower_pos (show 2 ≤ m+1 by omega) hr
  rw [← one_div_le_one_div h (one_div_pos.mpr (Weights.power_pos m)),one_div_one_div,inv_lower hm hr]
  rw [Weights.power,← card_range m,← prod_const,card_range]
  refine prod_le_prod₀ (fun i hi => factor_pos hr (mem_range.mp hi)) ?_
  intro i hi
  have t := mem_range.mp hi
  rw [factor,div_le_iff₀ (factor_den hr t)]
  field_simp
  linarith only [show (i:ℝ) ≤ m by exact_mod_cast t.le]

theorem lower_cap (hm : 15 ≤ m) (hr : 3 ≤ r) : lowerFail m r ≤ 23/50 := by
  have z : lowerFail m r ≤ lowerFail 15 r := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ i e ih => exact (lower_drop (by omega) (by omega)).trans ih
  refine z.trans ((lower_mono (by decide) (by decide : 2 ≤ 3) hr).trans ?_)
  rw [lower_eq (by decide) (by decide)]
  norm_num [Nat.choose]

end Erdos1020.Slice.Traces
end
end FileTraceMonotone
