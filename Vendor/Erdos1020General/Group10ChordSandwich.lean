module

public import Vendor.Erdos1020General.Group09CertSmall
public import Vendor.Erdos1020General.Group08WeightProduct

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/ChordSandwich.lean -/
section FileChordSandwich
/-! Upper estimates for M from the constant component, the linear
projection, and the lift correction. Here k is the smaller matching size. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem total_decomposition (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    (G : Family n) (H : Row n → ℝ) :
    let T := upperTest k r G H
    totalSlack k r G H =
      lowWeight (k+1) r * mean r T * avgSlack k r G H + ip r (D r T) T := by
  let T := upperTest k r G H
  have pos := rate_pos hr hn
  have pb := low_pos (by omega : 2 ≤ k+1) hr
  have q := slack_pair hk hr hn G H T
  have e : ip r (upperTest k r G H) (K r univ T) = ip r (K r univ T) T := comm _ _ _
  rw [e,mul_assoc (rate n r)] at q
  have s : rate n r * totalSlack k r G H =
      upWeight k r * mean r T - ip r (K r univ T) T := q
  have u : rate n r * (lowWeight (k+1) r * mean r T * avgSlack k r G H) =
      mean r T * (upWeight k r - mean r T) := by
    unfold avgSlack T
    field_simp
  apply mul_left_cancel₀ pos.ne'
  rw [s,mul_add,u,D_pair hr hn]
  ring

theorem Pair.sandwich (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    mixBound k r (excess r G H) ≤ totalSlack k r G H ∧
    totalSlack k r G H ≤
      lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H +
      lowWeight (k+1) r ^ 2 * energy k r G H + xParam k ^ 2/4 := by
  have h : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size h t pop).2.1
  refine ⟨p.mixed_total hk hr pop ls,?_⟩
  rw [total_decomposition h t hn,← scaled_energy h t hn,add_assoc]
  exact add_le_add_right ((p.blend_prob t k h).first_bound hk hr pop).2.1 _

theorem OnLine.total_upper (p : OnLine (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) :
    let e := excess r G H
    let T := upperTest k r G H
    let h := mean (r-1) H
    totalSlack k r G H ≤ varLimit n k r e h -
      mean r T / rate n r * (lowWeight k r - lowWeight (k+1) r) * (1-e) := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  have pos := rate_pos t hn
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have b := ((p.blend_prob t k a).first_bound hk hr pop).1.trans (p.test_variance (by omega) hn.le)
  dsimp only
  rw [total_decomposition a t hn,p.slack_mean hn.le]
  refine (add_le_add_right b _).trans_eq ?_
  field_simp
  ring

end Erdos1020.Slice
end
end FileChordSandwich

/- Erdos1020General/ChordClique.lean -/
section FileChordClique
/-! The density restriction at the clique. All analytic quantities
have been eliminated except e, h and the parameters k, r. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def cliqueTest (k r : ℕ) (e h : ℝ) :=
  let x := xParam k
  let y := 1/(r:ℝ)
  let a := upWeight (k+1) r
  let b := lowWeight (k+1) r
  let A := upWeight k r
  let B := lowWeight k r
  let d := B-b
  let mu := A + d*(1-e)
  (1-x*y)*(1+x)*A^2*e+B^2*(1-(1-y)*(1-x*y))*a*(1-h)+
    ((k-y)*mu-d*e)*d ≤ a*b

theorem lift_eq (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    liftFactor n r = (1-1/(r:ℝ)) * (1-xParam k*(1/(r:ℝ))) := by
  have cap := (off_size hk hr pop).1
  have m : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  have t : n-(r-1) = k*r := by
    have := (off_size hk hr pop).2.1
    omega
  rw [liftFactor,t,cap,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_sub (by omega : 1 ≤ k*r),Nat.cast_mul,Nat.cast_one,xParam]
  have pos : (0:ℝ) < r := by positivity
  have pos' : (0:ℝ) < k := by positivity
  field_simp

theorem div_rate (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (z : ℝ) :
    z / rate n r = ((k:ℝ)-1/(r:ℝ))*z := by
  rw [rate,(off_size hk hr pop).1,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
    (by positivity : k*r ≠ 0)),Nat.cast_mul,Nat.cast_one,div_div_eq_mul_div]
  have pos : (0:ℝ) < r := by positivity
  field_simp

theorem Obstruction.clique (p : Obstruction (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    cliqueTest k r (excess r G H) (mean (r-1) H) := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1.le
  have z := (p.mixed_total hk hr pop ls).trans (p.total_upper hk hr pop)
  dsimp only [varLimit,mixBound] at z
  rw [lift_eq a t pop,div_rate a t pop,p.test_average hn,p.densities.2] at z
  have d := sub_pos.mpr (p.nontrivial (by omega) t).1
  dsimp only [cliqueTest]
  apply le_of_mul_le_mul_right _ d
  rw [p.densities.2]
  unfold upWeight at z ⊢
  linarith only [z]

theorem OnLine.energy_test (p : OnLine (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    let e := excess r G H
    let d := lowWeight k r - lowWeight (k+1) r
    let mu := upWeight k r + d*(1-e)
    mixBound k r e + ((k:ℝ)-1/(r:ℝ))*mu*d*(1-e) ≤
      lowWeight (k+1) r^2 * energy k r G H + xParam k ^ 2/4 := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  obtain ⟨l,u⟩ := p.sandwich hk hr pop ls
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have pr := rate_pos t hn
  have eq : lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(mean r (upperTest k r G H) / rate n r) *
        (lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) := by
    rw [p.slack_mean hn.le]
    field_simp
  rw [eq,div_rate a t pop,p.test_average hn.le] at u
  dsimp only
  linarith only [l,u]

end Erdos1020.Slice
end
end FileChordClique

/- Erdos1020General/CertWindow.lean -/
section FileCertWindow
/-! Plug the spectral and density estimates into the seven-region split.
The numerical conditions in WeightBounds concern two integer parameters
only. The exterior and energy lower bounds are separate inputs. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

structure WeightBounds (k r : ℕ) : Prop where
  third : 1/3 ≤ lowWeight (k+1) r
  gap : ∀ e h, 0 ≤ e → e < 1 → h = upWeight (k+1) r * (1-e) →
    cliqueTest k r e h → 13/50 ≤ h

def EnergyInput : Prop :=
  ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → Smaller (k+1) r →
    ∀ (G : Family ((k+1)*r-1)) (H : Row ((k+1)*r-1) → ℝ), Obstruction (k+1) r G H →
      excess r G H ≤ 61/100 → floorV (k+1) r ≤ energy k r G H

def ExteriorInput : Prop :=
  ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → Smaller (k+1) r →
    ∀ (G : Family ((k+1)*r-1)) (H : Row ((k+1)*r-1) → ℝ), Obstruction (k+1) r G H →
      3/100 ≤ exteriorAverage (k+1) r G H

theorem Pair.exterior_range (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 3 ≤ r) :
    0 ≤ exteriorAverage (k+1) r G H ∧ exteriorAverage (k+1) r G H ≤ 1 :=
  score_range hk (by omega) (avg_range fun X _ => ind_range G X) (avg_range fun Y _ => p.range Y)

theorem Obstruction.excess_cap (p : Obstruction (k+1) r G H)
    (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (w : WeightBounds k r) : excess r G H ≤ 61/100 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have e := (p.gap_prob (by omega)).mean_range.1
  rw [gap_mean hn.le] at e
  have lt := (p.nontrivial (by omega) (by omega)).1
  have d := w.gap _ _ e lt p.densities.2 (p.clique hk hr pop ls)
  rw [p.densities.2,upWeight] at d
  linarith only [d,mul_le_mul_of_nonneg_right w.third (sub_nonneg.mpr lt.le)]

theorem assemble_windows (w : ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → WeightBounds k r)
    (energyInput : EnergyInput) (exteriorInput : ExteriorInput) : BoundsInput := by
  intro k r hk hr s G H p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have m : 3 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have h : 2 ≤ k := by omega
  have cap := p.excess_cap m hr rfl (s hk).1 (w k r m hr)
  have hn := (off_size h t (n := (k+1)*r-1) rfl).2.1
  exact ⟨p.edge (by omega) t rfl,cap,energyInput k r m hr s G H p cap,
    p.energy_cap h t hn (w k r m hr).third,exteriorInput k r m hr s G H p,
    (p.exterior_range h hr).2⟩

end Erdos1020.Slice
end
end FileCertWindow

/- Erdos1020General/CliqueScalar.lean -/
section FileCliqueScalar
/-! A rational relaxation of the density test. It suffices to check
the signs for three, four, and at least five marks separately. -/

noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}

def testAt (M y a A B d D : ℝ) : Prop :=
  a*(1-a) < (1-1/M*y)*(1+1/M)*A^2*(1-(33/125)/a) +
    B^2*y*a*(1-33/125) + ((M-y)*A-D)*d

theorem scalar {M y a A B d D b t e h : ℝ}
    (m : 3 ≤ M) (yl : 0 ≤ y) (yu : y ≤ 1/3)
    (pa : 1/2 ≤ a) (pA : 1/2 ≤ A) (pB : 0 ≤ B)
    (lo : 0 ≤ d) (hi : D ≤ 1/10)
    (ba : a ≤ 1-b) (tA : A ≤ 1-t) (tB : B ≤ t)
    (dl : d ≤ t-b) (du : t-b ≤ D)
    (test : testAt M y a A B d D)
    (eu : e < 1) (he : h = (1-b)*(1-e))
    (cond : (1-1/M*y)*(1+1/M)*(1-t)^2*e +
      t^2*(1-(1-y)*(1-1/M*y))*(1-b)*(1-h) +
      ((M-y)*(1-t+(t-b)*(1-e))-(t-b)*e)*(t-b) ≤ (1-b)*b) :
    33/125 < h := by
  by_contra! hsmall
  have ap : 0 < a := by linarith
  have al : 0 < A := by linarith
  have mp : 0 < M := by linarith
  have dp := lo.trans dl
  have xy : 0 ≤ 1/M*y := by positivity
  have xy' : 1/M*y ≤ 1 :=
    (mul_le_of_le_one_left yl (by rw [div_le_iff₀ mp]; linarith)).trans (by linarith)
  have l : 1-33/125/a ≤ e := by
    rw [sub_le_comm,le_div_iff₀ ap]
    linarith only [he,hsmall,mul_le_mul_of_nonneg_right ba (sub_nonneg.mpr eu.le)]
  have lp : 0 ≤ 1-33/125/a := sub_nonneg.mpr ((div_le_iff₀ ap).mpr (by linarith))
  have ul : a*(1-a) ≥ (1-b)*b := by
    linarith only [mul_nonneg (sub_nonneg.mpr ba) (by linarith : 0 ≤ a-b)]
  have l1 : (1-1/M*y)*(1+1/M)*A^2*(1-33/125/a) ≤
      (1-1/M*y)*(1+1/M)*(1-t)^2*e :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ al.le tA 2)
      (mul_nonneg (sub_nonneg.mpr xy') (by positivity))) l lp
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr xy') (by positivity)) (sq_nonneg _))
  have inner : y ≤ 1-(1-y)*(1-1/M*y) := by
    linarith only [mul_nonneg (by linarith : 0 ≤ 1-y) xy]
  have l2 : B^2*y*a*(1-33/125) ≤ t^2*(1-(1-y)*(1-1/M*y))*(1-b)*(1-h) := by
    have j := mul_le_mul (pow_le_pow_left₀ pB tB 2) inner yl (sq_nonneg _)
    have j' := mul_le_mul j ba ap.le (mul_nonneg (sq_nonneg _) (yl.trans inner))
    exact mul_le_mul j' (sub_le_sub_left hsmall 1) (by norm_num)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (yl.trans inner)) (ap.le.trans ba))
  have body : 0 ≤ (M-y)*A-D := by
    linarith only [hi,mul_le_mul (by linarith : 8/3 ≤ M-y) pA (by norm_num) (by linarith)]
  have l3 : ((M-y)*A-D)*d ≤ ((M-y)*(1-t+(t-b)*(1-e))-(t-b)*e)*(t-b) := by
    have price : (M-y)*A-D ≤ (M-y)*(1-t+(t-b)*(1-e))-(t-b)*e :=
      sub_le_sub (mul_le_mul_of_nonneg_left
        (tA.trans (le_add_of_nonneg_right (mul_nonneg dp (sub_nonneg.mpr eu.le)))) (by linarith))
        ((mul_le_of_le_one_right dp eu.le).trans du)
    exact mul_le_mul price dl lo (body.trans price)
  exact (not_lt.mpr ((add_le_add (add_le_add l1 l2) l3).trans (cond.trans ul))) test

theorem sign_three {y : ℝ} (yu : y ≤ 1/3) :
    testAt 3 y (37/64) (5/9) (3/7) (21/1000) (4/9-39/100) := by
  unfold testAt
  linarith

theorem sign_four {y : ℝ} (yu : y ≤ 1/3) :
    testAt 4 y (1-256/625) (37/64) (1/3) (1/(6*4*(4+1))) (9/100) := by
  unfold testAt
  linarith

def aMin (M : ℝ) := 1-linear (1/M)
def bigMin (M : ℝ) := 1-46/125-23/(100*M)

set_option maxHeartbeats 800000 in
theorem sign_many (hm : 5 ≤ m) (hr : 3 ≤ r) :
    testAt m (1/r) (aMin m) (bigMin m) (1/3) (1/(6*m*(m+1))) (9/100) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hr
  have am : aMin (5+(j:ℝ)) = (372+79*(j:ℝ))/(125*(5+j)) := by
    rw [aMin,linear]
    field_simp
    ring
  unfold testAt
  push_cast
  rw [am,bigMin]
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity

end Erdos1020.Slice.Weights
end
end FileCliqueScalar

/- Erdos1020General/CliqueGap.lean -/
section FileCliqueGap
/-! A missing upper row forces lower density above 33/125.
Consequently e < 151/250 at every obstruction with at least four rows. -/

noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}

theorem bigMin_bound (hm : 5 ≤ m) (hr : 2 ≤ r) :
    bigMin m ≤ 1 - lowWeight m r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have a : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  have h := affine (by omega : 3 ≤ j) hr
  have t : linear (1/(j:ℝ)) ≤ 46/125+23/(100*(j+1)) := by
    rw [linear]
    field_simp
    linarith
  rw [bigMin,Nat.cast_succ]
  linarith only [h,t]

theorem test_gap (hm : 3 ≤ m) (hr : 3 ≤ r) {e h : ℝ} (eu : e < 1)
    (he : h = upWeight (m+1) r * (1-e)) (test : cliqueTest m r e h) : 33/125 < h := by
  have rt : 2 ≤ r := by omega
  have yl : (0:ℝ) ≤ 1/r := by positivity
  have yu : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have m' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have small := upper (by omega : 4 ≤ m+1) rt
  by_cases a : m = 3
  · subst m
    obtain ⟨b,t,lo,dl⟩ := four_bounds hr
    exact scalar (by norm_num : (3:ℝ) ≤ 3) yl yu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [small]) (by linarith only [t]) b dl
      (by linarith only [t,lo]) (sign_three yu) eu he (by simpa [cliqueTest,xParam,upWeight] using test)
  have k : 4 ≤ m := by omega
  have b := third (by omega : 2 ≤ m) rt
  have dl := delta (by omega : 2 ≤ m) rt
  have du : lowWeight m r - lowWeight (m+1) r ≤ 9/100 := by
    linarith only [upper k rt,third (by omega : 2 ≤ m+1) rt]
  by_cases c : m = 4
  · subst m
    have low : lowWeight (4+1) r ≤ 256/625 :=
      (upper_limit (by decide : 3 ≤ 4) rt).trans (by norm_num [power])
    push_cast at dl
    refine scalar (by norm_num : (3:ℝ) ≤ 4) yl yu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [low]) (by linarith only [upper k rt])
      b dl du (sign_four yu) eu he ?_
    simpa [cliqueTest,xParam,upWeight] using test
  have l : 5 ≤ m := by omega
  have mp : (5:ℝ) ≤ m := by exact_mod_cast l
  have u : 1/2 ≤ aMin m := by rw [aMin,linear]; field_simp; linarith
  have v : 1/2 ≤ bigMin m := by rw [bigMin]; field_simp; linarith
  exact scalar m' yl yu u v (by norm_num) (by positivity) (by norm_num)
    (sub_le_sub_left (affine hm rt) 1) (bigMin_bound l rt) b dl du
    (sign_many l hr) eu he test

theorem bounds (m r : ℕ) (hm : 3 ≤ m) (hr : 3 ≤ r) : WeightBounds m r := by
  refine ⟨third (by omega) (by omega),?_⟩
  intro e h _ u he cl
  linarith only [test_gap hm hr u he cl]

end Erdos1020.Slice.Weights

open Finset EMC
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem Obstruction.clique_gap (p : Obstruction (k+1) r G H)
    (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    33/125 < mean (r-1) H ∧ excess r G H < 151/250 := by
  have t : 2 ≤ r := by omega
  have u := (p.nontrivial (by omega) t).1
  have a := Weights.test_gap hk hr u p.densities.2 (p.clique hk hr pop ls)
  refine ⟨a,?_⟩
  rw [p.densities.2,upWeight] at a
  linarith only [a,mul_le_mul_of_nonneg_right (Weights.third (by omega : 2 ≤ k+1) t)
    (sub_nonneg.mpr u.le)]

theorem gap_windows : EnergyInput → ExteriorInput → BoundsInput :=
  assemble_windows Weights.bounds

end Erdos1020.Slice
end
end FileCliqueGap

/- Erdos1020General/FirstCoarse.lean -/
section FileFirstCoarse
/-! The mixed inequality already bounds the linear energy away from
zero when either parameter is small. Here k counts the marked labels. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {e : ℝ}

def loss (k r : ℕ) (e : ℝ) :=
  let d := lowWeight k r - lowWeight (k+1) r
  ((k:ℝ)-1/(r:ℝ))*(upWeight k r+d*(1-e))*d

theorem loss_base (hk : 3 ≤ k) (hr : 3 ≤ r) (eu : e ≤ 1) {a d : ℝ}
    (l : 0 ≤ a) (a0 : a ≤ upWeight k r) (pos : 0 ≤ d)
    (dl : d ≤ lowWeight k r - lowWeight (k+1) r) :
    ((k:ℝ)-1/(r:ℝ))*a*d ≤ loss k r e := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have f : 0 ≤ (k:ℝ)-1/(r:ℝ) := by linarith only [y,show (3:ℝ) ≤ k by exact_mod_cast hk]
  have z := a0.trans (le_add_of_nonneg_right (mul_nonneg (pos.trans dl) (sub_nonneg.mpr eu)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left z f) dl pos (mul_nonneg f (l.trans z))

theorem mix_base (hk : 3 ≤ k) (hr : 3 ≤ r) (ep : 0 ≤ e) (el : e ≤ 1) {a : ℝ}
    (ap : 0 ≤ a) (la : a ≤ upWeight k r) :
    a^2 * e * (1-e) ≤ mixBound k r e := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have s : 1 ≤ (1-xParam k*(1/(r:ℝ)))*(1+xParam k) := by
    have q := mul_le_mul y (add_le_add_right (x_half (by omega : 2 ≤ k)) 1)
      (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left q xp,xp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ ap la 2).trans (le_mul_of_one_le_left (sq_nonneg _) s)) ep) (sub_nonneg.mpr el)

theorem first_general (hk : 4 ≤ k) (hr : 3 ≤ r) (ep : 0 ≤ e) (eu : e < 151/250) :
    (3/400)*xParam k + (11/100)*e + xParam k ^ 2/4 ≤
      mixBound k r e + loss k r e * (1-e) := by
  have kp : (4:ℝ) ≤ k := by exact_mod_cast hk
  have u : e ≤ 1 := by linarith
  have a : 37/64 ≤ upWeight k r := by
    rw [upWeight]
    linarith only [Weights.upper hk (by omega : 2 ≤ r)]
  have l : 7/100*xParam k ≤ loss k r e := by
    refine le_trans ?_ (loss_base (by omega) hr u (by norm_num) a (by positivity)
      (Weights.delta (by omega) (by omega)))
    unfold xParam
    field_simp
    have rp : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]
  have m : 13/100*e ≤ mixBound k r e := by
    refine le_trans ?_ (mix_base (by omega) hr ep u (by norm_num) a)
    linarith only [mul_le_mul_of_nonneg_left eu.le ep,ep]
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have h : xParam k ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) kp
  linarith only [m,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr u),ep,
    mul_le_mul_of_nonneg_left h xp,mul_le_mul_of_nonneg_left h ep]

theorem first_four (hr : 3 ≤ r) (ep : 0 ≤ e) (eu : e < 151/250) :
    (3/400)*xParam 3 + (11/100)*e + xParam 3 ^ 2/4 ≤
      mixBound 3 r e + loss 3 r e * (1-e) := by
  have y : (1:ℝ)/r ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  obtain ⟨_,cap,_,d⟩ := Weights.four_bounds hr
  have a : 5/9 ≤ upWeight 3 r := by rw [upWeight]; linarith
  have u : e ≤ 1 := by linarith
  have l : 31/1000 ≤ loss 3 r e := by
    refine le_trans ?_ (loss_base (by decide) hr u (by norm_num) a (by norm_num) d)
    push_cast
    linarith
  have m : 144/1000*e ≤ mixBound 3 r e := by
    have s : 32/27 ≤ (1-xParam 3*(1/(r:ℝ)))*(1+xParam 3) := by
      unfold xParam
      push_cast
      linarith
    have p := mul_le_mul s (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/9) a 2)
      (sq_nonneg _) (by linarith only [s])
    unfold mixBound
    linarith only [ep,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p ep)
      (sub_nonneg.mpr u),mul_le_mul_of_nonneg_left eu.le ep]
  have q : xParam 3 = 1/3 := by norm_num [xParam]
  rw [q]
  linarith only [ep,m,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr u)]

theorem Obstruction.coarse (p : Obstruction (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    (3/400)*xParam k + (11/100)*excess r G H ≤ lowWeight (k+1) r ^ 2 * energy k r G H := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have ep := (p.gap_prob (by omega)).mean_range.1
  rw [gap_mean hn.le] at ep
  have eu := (p.clique_gap hk hr pop ls).2
  have t := p.energy_test hk hr pop ls
  apply le_of_add_le_add_right (a := xParam k ^ 2/4)
  refine le_trans ?_ t
  rcases hk.eq_or_lt with rfl | v
  · exact first_four hr ep eu
  exact first_general v hr ep eu

end Erdos1020.Slice
end
end FileFirstCoarse

/- Erdos1020General/FirstStrips.lean -/
section FileFirstStrips
/-! No fourth moment estimate is needed outside the corner where
both m and r are at least 24. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem weight_quarter (hk : 2 ≤ k) (hr : 2 ≤ r) : 1/4 ≤ failure k r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have a : (2:ℝ) ≤ r := by exact_mod_cast hr
  have b : 1/((r:ℝ)-1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h : 1/failure (k+1) r ≤ 4 := (Weights.inv_D_upper (by omega) hr).trans (by linarith)
  rw [div_le_iff₀ (failure_pos hk hr)] at h
  linarith only [h]

theorem star_quarter (hk : 2 ≤ k) (hr : 2 ≤ r) : 1/4 ≤ 1-target k r := by
  have a := failure_ratio hk hr
  have z : 0 ≤ eMin k r := by
    rw [eMin,target_eq hk hr rfl,sub_sub_cancel,ChordCut.avoidance]
    positivity
  linarith only [a,z,weight_quarter hk hr]

theorem energy_nonneg (hr : 1 ≤ r) (hn : r < n) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    0 ≤ energy k r G H :=
  mul_nonneg (kap_pos_nat hr hn).le (sum_nonneg fun _ _ => sq_nonneg _)

theorem OnLine.min_rate (p : OnLine k r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = k*r-1) : 1/(r:ℝ) * (1/4) ≤ excess r G H :=
  (mul_le_mul_of_nonneg_left (star_quarter hk hr) (by positivity)).trans (p.edge hk hr pop)

theorem Obstruction.energy_pos (p : Obstruction (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) : 0 < energy k r G H := by
  have e := p.min_rate (by omega) (by omega) pop
  have u := p.coarse hk hr pop ls
  have pos := x_pos (by omega : 2 ≤ k)
  exact pos_of_mul_pos_right (by linarith only [u,e,pos,show 0 < 1/(r:ℝ) by positivity] :
    0 < lowWeight (k+1) r^2 * energy k r G H) (sq_nonneg _)

theorem Obstruction.strip (p : Obstruction (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : k ≤ 23 ∨ r ≤ 23) :
    1/1000 < energy k r G H := by
  have lo := p.min_rate (by omega) (by omega) pop
  have u := p.coarse hk hr pop ls
  have v := p.energy_pos hk hr pop ls
  have b2 : lowWeight (k+1) r ^ 2 ≤ 1/4 :=
    (pow_le_pow_left₀ (low_pos (by omega) (by omega)).le
      (Weights.upper (by omega) (by omega)) 2).trans (by norm_num)
  have z := u.trans (mul_le_mul_of_nonneg_right b2 v.le)
  rcases small with sk | sr
  · have x : (1:ℝ)/23 ≤ xParam k := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast sk)
    linarith only [lo,x,z,show (0:ℝ) ≤ 1/r by positivity]
  have y : (1:ℝ)/23 ≤ 1/r := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast sr)
  linarith only [lo,y,z,x_pos (by omega : 2 ≤ k)]

def CornerInput : Prop :=
  ∀ k r : ℕ, 24 ≤ k → 24 ≤ r → LSStatement k r →
    ∀ (G : Family ((k+1)*r-1)) (H : Row ((k+1)*r-1) → ℝ),
      Obstruction (k+1) r G H → 1/16 < energy k r G H

theorem by_corner (corner : CornerInput) : EnergyInput := by
  intro k r hk hr s G H p _
  have small := (s (by omega)).1
  unfold floorV
  split
  · exact (corner k r (by omega) (by omega) small G H p).le
  exact (p.strip hk hr rfl small (by omega)).le

end Erdos1020.Slice
end
end FileFirstStrips

/- Erdos1020General/TailRange.lean -/
section FileTailRange
/-! Scalar estimates in the corner m,r ≥ 24. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {e : ℝ}

def inflation (n r : ℕ) := ((n:ℝ)-1)/(n-r)

theorem inv24 (hk : 24 ≤ k) : 1/(k:ℝ) ≤ 1/24 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)

theorem corner_weights (hk : 24 ≤ k) (hr : 24 ≤ r) :
    351/1000 ≤ lowWeight (k+1) r ∧ lowWeight (k+1) r ≤ lowWeight k r ∧
    lowWeight k r ≤ 377/1000 := by
  have t : 2 ≤ r := by omega
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have u := Weights.delta (by omega : 2 ≤ k) t
  refine ⟨le_trans ?_ (Weights.tail (by omega) t),?_,?_⟩
  · linarith only [inv24 hr]
  · linarith only [u,show 0 ≤ 1/(6*(k:ℝ)*(k+1)) by positivity]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine (Weights.affine (by omega) t).trans ?_
  have jp : (23:ℝ) ≤ j := by exact_mod_cast (show 23 ≤ j by omega)
  unfold Weights.linear
  field_simp
  linarith only [jp]

theorem corner_inflation (hk : 24 ≤ k) (hr : 24 ≤ r) (pop : n = (k+1)*r-1) :
    inflation n r ≤ 521/500 := by
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have pos : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast hn)
  have f : (n:ℝ) = ((k:ℝ)+1)*r - 1 := by
    rw [pop,Nat.cast_sub (show 1 ≤ (k+1)*r by omega),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [inflation,div_le_iff₀ pos]
  linarith only [f,rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]

theorem corner_loss (hk : 24 ≤ k) (hr : 24 ≤ r) (eu : e ≤ 1) :
    199/2000 * xParam k ≤ loss k r e := by
  have a : 623/1000 ≤ upWeight k r := by
    rw [upWeight]
    linarith only [(corner_weights hk hr).2.2]
  refine le_trans ?_ (loss_base (by omega) (by omega) eu (by norm_num) a (by positivity)
    (Weights.delta (by omega) (by omega)))
  have kp : (24:ℝ) ≤ k := by exact_mod_cast hk
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  unfold xParam
  field_simp
  linarith only [rp,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) r)]

theorem corner_mix (hk : 24 ≤ k) (hr : 24 ≤ r) (ep : 0 ≤ e) (eu : e ≤ 1) :
    (623/1000)^2*e*(1-e) ≤ mixBound k r e := by
  refine mix_base (by omega) (by omega) ep eu (by norm_num) ?_
  rw [upWeight]
  linarith only [(corner_weights hk hr).2.2]

theorem Obstruction.small_rates (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    xParam k ≤ 2*energy k r G H ∧ excess r G H ≤ 2/5*energy k r G H ∧
    excess r G H ≤ 1/40 ∧ 607/1000 ≤ mean (r-1) H := by
  have s : 3 ≤ k := by omega
  have t : 3 ≤ r := by omega
  have lt := (p.nontrivial (by omega) (by omega)).1
  have ep : 0 ≤ excess r G H := (by positivity : 0 ≤ 1/(r:ℝ)*(1/4)).trans
    (p.min_rate (by omega) (by omega) pop)
  have v := p.energy_pos s t pop ls
  have xp := (x_pos (by omega : 2 ≤ k)).le
  obtain ⟨bl,bb,bu⟩ := corner_weights hk hr
  have b2 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ lowWeight (k+1) r) (bb.trans bu) 2) v.le
  have e : excess r G H ≤ 81/1000 := by
    linarith only [(p.coarse s t pop ls).trans b2,xp,small]
  have mm := add_le_add (corner_mix hk hr ep lt.le)
    (mul_le_mul_of_nonneg_right (corner_loss hk hr lt.le) (sub_nonneg.mpr lt.le))
  have g := mm.trans (p.energy_test s t pop ls)
  have x := mul_le_mul_of_nonneg_left (inv24 hk) xp
  change xParam k * xParam k ≤ _ at x
  have a : (199/2000*(919/1000)-1/96)*xParam k + (623/1000)^2*(919/1000)*excess r G H ≤
      (377/1000)^2 * energy k r G H := by
    linarith only [g,x,b2,mul_le_mul_of_nonneg_left e xp,mul_le_mul_of_nonneg_left e ep]
  have z : excess r G H ≤ 2/5*energy k r G H := by linarith only [a,xp,v]
  have j : excess r G H ≤ 1/40 := by linarith only [z,small]
  refine ⟨by linarith only [a,ep,v],z,j,?_⟩
  rw [p.densities.2,upWeight]
  linarith only [mul_le_mul (by linarith : 623/1000 ≤ 1-lowWeight (k+1) r)
    (by linarith : 39/40 ≤ 1-excess r G H) (by norm_num) (by linarith)]

end Erdos1020.Slice
end
end FileTailRange

/- Erdos1020General/TailMean.lean -/
section FileTailMean
/-! Retain the negative mean of U in the total slack bound. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def supportMass (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ip r (nested (r-1) H) (slack k r G H)

theorem Pair.mass_le (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    lowWeight (k+1) r * supportMass k r G H ≤ totalSlack k r G H := by
  rw [totalSlack,split_pair]
  have u := p.gap_slack (by omega) (by omega) pop ls
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (up_nonneg (by omega) (by omega)) u)) (low_pos (by omega) (by omega)).le

theorem OnLine.mean_cost (p : OnLine (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) :
    lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(loss k r (excess r G H) * (1-excess r G H)) := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size a t pop).2.1
  have pb := low_pos (by omega : 2 ≤ k+1) t
  have pr := rate_pos t hn
  have eq : lowWeight (k+1) r * mean r (upperTest k r G H) * avgSlack k r G H =
      -(mean r (upperTest k r G H) / rate n r) *
        (lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) := by
    rw [p.slack_mean hn.le]
    field_simp
  rw [eq,div_rate a t pop,p.test_average hn.le,loss]
  ring

theorem Obstruction.mean_sign (p : Obstruction (k+1) r G H)
    (hk : 3 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1) : avgSlack k r G H ≤ 0 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have s := rate_pos (by omega : 2 ≤ r) hn
  have d := Weights.delta (by omega : 2 ≤ k) (by omega : 2 ≤ r)
  have a := (p.nontrivial (by omega) (by omega)).1
  rw [p.slack_mean hn.le]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ((by positivity : 0 ≤ 1/(6*(k:ℝ)*(k+1))).trans d))
    (sub_nonneg.mpr a.le)) (mul_pos s b).le

theorem Obstruction.mass_bound (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    supportMass k r G H ≤ 377/1000*energy k r G H - 227/1000*xParam k := by
  have v := p.energy_pos (by omega) (by omega) pop ls
  have e := (p.small_rates hk hr pop ls small).2.2.1
  have xp := (x_pos (by omega : 2 ≤ k)).le
  have lt := (p.nontrivial (by omega) (by omega)).1
  have w := (corner_weights hk hr).2
  have b := w.1.trans w.2
  have pos := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have u := (p.mass_le (by omega) (by omega) pop ls).trans
    (p.sandwich (by omega) (by omega) pop ls).2
  rw [p.mean_cost (by omega) (by omega) pop] at u
  have g := mul_le_mul (corner_loss hk hr lt.le)
    (by linarith : 39/40 ≤ 1-excess r G H) (by norm_num)
    ((by positivity : 0 ≤ 199/2000*xParam k).trans (corner_loss hk hr lt.le))
  have x : xParam k * xParam k ≤ (1/24)*xParam k :=
    mul_le_mul_of_nonneg_right (inv24 hk) xp
  apply le_of_mul_le_mul_left _ pos
  linarith only [u,g,x,xp,mul_le_mul_of_nonneg_right b xp,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b pos.le) v.le]

end Erdos1020.Slice
end
end FileTailMean

/- Erdos1020General/TailSpectral.lean -/
section FileTailSpectral
/-! Spectral estimates for the second field J and for the higher
components of U. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def higherSlack (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  slack k r G H X - avgSlack k r G H - lin (label k r G H) X

theorem lin_blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) :
    linPart r (blend r G H a b) =
      fun X => a * linPart r (ind G) X + b * linPart r (nested (r-1) H) X := by
  ext X
  unfold linPart lin
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold coeff blend
  simp only [add_mul,mul_assoc,avg_add,avg_mul_left]
  ring

theorem gram_blend (r : ℕ) (G : Family n) (H : Row n → ℝ) (a b : ℝ) :
    let V := nested (r-1) H
    linearGram r (blend r G H a b) (blend r G H a b) =
      a^2 * linearGram r (ind G) (ind G) + 2*a*b*linearGram r (ind G) V + b^2 * linearGram r V V := by
  dsimp only [linearGram,ip]
  rw [lin_blend]
  simp only [dot,← avg_mul_left,← avg_add]
  refine avg_congr fun X _ => ?_
  ring

theorem Pair.lift_energy (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r) (hn : r < n) :
    linearGram r (nested (r-1) H) (nested (r-1) H) ≤ energy k r G H := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have e := scaled_energy a t hn G H
  rw [upperTest,gram_blend] at e
  have c := mul_nonneg (sq_nonneg (upWeight k r)) (linear_size (by omega) hn (ind G)).1
  have d := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (up_nonneg a t)) (low_pos a t).le) (p.cross t hn)
  have f := (linear_size (by omega) hn (nested (r-1) H)).1
  have g : lowWeight (k+1) r ≤ lowWeight k r := sub_nonneg.mp
    (le_trans (by positivity) (Weights.delta a t))
  have b := low_pos (by omega : 2 ≤ k+1) t
  apply le_of_mul_le_mul_left _ (pow_pos b 2)
  linarith only [e,c,d,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.le g 2) f]

theorem Pair.second_bound (p : Pair (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    ip r (secondField r H) (secondField r H) ≤ energy k r G H + xParam k ^ 2/4 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have l : Probability r (nested (r-1) H) := fun X _ => avg_range fun Y _ => p.range Y
  rw [second_eq hn.le]
  exact (l.first_bound hk hr pop).2.2.trans (add_le_add_left (p.lift_energy hk hr hn) _)

theorem higher_rep (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    (G : Family n) (H : Row n → ℝ) :
    Drest r (upperTest k r G H) = fun X => lowWeight (k+1) r * higherSlack k r G H X := by
  ext X
  have pb := low_pos (by omega : 2 ≤ k+1) hr
  have pr := rate_pos hr hn
  rw [Drest,D,Fintype.card_fin,ratio_one,label_lin hk hr,higherSlack,slack,avgSlack]
  change (_ - _)/rate n r - 0 - _ = _
  field_simp
  ring

theorem Pair.higher_bound (p : Pair (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (pop : n = (k+1)*r-1) :
    lowWeight (k+1) r ^ 2 * ip r (higherSlack k r G H) (higherSlack k r G H) ≤ xParam k^2 / 4 := by
  have a : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := off_size a t pop
  have b := ((p.blend_prob t k a).first_bound hk hr pop).2.2
  rw [add_comm,← sub_le_iff_le_add,← second_pair (by omega : 0 < r)
    (by simpa using hn.2.2 : 2*r ≤ Fintype.card (Fin n)),higher_rep a t hn.2.1,ip,
    scale,comm,scale,← mul_assoc,← sq] at b
  exact b

end Erdos1020.Slice
end
end FileTailSpectral

/- Erdos1020General/TailField.lean -/
section FileTailField
/-! Quadratic bounds for J and the higher part of U in the corner.
We will use them only after assuming that the linear energy is small. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem Pair.small_higher (p : Pair (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) :
    ip r (higherSlack k r G H) (higherSlack k r G H) ≤ 203/100 * xParam k ^ 2 := by
  have a := (corner_weights hk hr).1
  have b := p.higher_bound (by omega) (by omega) pop
  have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 351/1000) a 2
  have d : 0 ≤ ip r (higherSlack k r G H) (higherSlack k r G H) := EMC.Spec.nonneg _ _
  linarith only [b,d,mul_le_mul_of_nonneg_right c d,sq_nonneg (xParam k)]

theorem Obstruction.small_second (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    ip r (secondField r H) (secondField r H) ≤ (1011/1000)^2*energy k r G H := by
  have v := p.energy_pos (by omega) (by omega) pop ls
  have a := (p.small_rates hk hr pop ls small).1
  have b := p.second_bound (by omega) (by omega) pop
  have t : xParam k ≤ 1/24 := inv24 hk
  linarith only [b,v,mul_le_mul t a (x_pos (by omega)).le (by norm_num)]

theorem Pair.weighted_norm (p : Pair (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (hn : r < n) :
    let T := upperTest k r G H
    let L := lin (label k r G H)
    let f := fun X => (upWeight k r - T X) * L X
    ip r f f ≤ (649/1000)^2 * energy k r G H := by
  obtain ⟨bl,bb,bu⟩ := corner_weights hk hr
  have a : 351/1000 ≤ lowWeight k r := bl.trans bb
  rw [energy,variance_eq (by omega) hn (label_zero _ _ _ _)]
  dsimp only [ip,dot,mean]
  rw [← avg_mul_left]
  refine avg_mono fun X hx => ?_
  have h := p.blend_prob (by omega) k (by omega) X hx
  have s : (upWeight k r - upperTest k r G H X)^2 ≤ (649/1000)^2 := by
    unfold upWeight
    exact sq_le_sq' (by linarith only [bu,h.2]) (by linarith only [a,h.1])
  rw [← sq,mul_pow]
  exact mul_le_mul_of_nonneg_right s (sq_nonneg _)

theorem mixed_young {v : ℝ} {f g : Row n → ℝ}
    (a : ip r f f ≤ (1011/1000)^2*v) (b : ip r g g ≤ (649/1000)^2*v) :
    -(1011/1000)*(649/1000)*v ≤ ip r f g := by
  have z := EMC.Spec.nonneg (space r (Fin n)) (fun X => 649*f X + 1011*g X)
  have e : ip r (fun X => 649*f X + 1011*g X) (fun X => 649*f X + 1011*g X) =
      649^2 * ip r f f + 2*649*1011 * ip r f g + 1011^2 * ip r g g := by
    simp only [ip,dot,← avg_mul_left,← avg_add]
    refine avg_congr fun X _ => ?_
    ring
  change 0 ≤ ip _ _ _ at z
  linarith only [e,a,b,z]

theorem Obstruction.mixed_loss (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    -(117/1000) ≤ mixed k r G H H (label k r G H) := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have e := mixed_young (p.small_second hk hr pop ls small) (p.weighted_norm hk hr hn)
  rw [mixed,le_div_iff₀ (low_pos (by omega) (by omega))]
  linarith only [small,e,(corner_weights hk hr).1]

theorem Obstruction.boundary_min (p : Obstruction (k+1) r G H) (hk : 24 ≤ k) (hr : 24 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (small : energy k r G H ≤ 1/16) :
    (1-(1/24)^2)*(607/1000)*energy k r G H-117/1000*xParam k ≤
      moment r H (label k r G H) (slack k r G H) (xParam k) := by
  have h := (p.small_rates hk hr pop ls small).2.2.2
  have v := p.energy_pos (by omega) (by omega) pop ls
  have w : 1-((1:ℝ)/24)^2 ≤ 1-1/(k:ℝ)*(1/(r:ℝ)) := by
    rw [sq]
    exact sub_le_sub_left (mul_le_mul (inv24 hk) (inv24 hr) (by positivity) (by positivity)) 1
  have a := mul_le_mul_of_nonneg_right (mul_le_mul w h (by norm_num)
    ((by norm_num : (0:ℝ) ≤ 1-(1/24)^2).trans w)) v.le
  have b := mul_le_mul_of_nonneg_left (p.mixed_loss hk hr pop ls small) (x_pos (by omega : 2 ≤ k)).le
  refine le_trans ?_ (p.first_lower (by omega) (by omega) pop ls)
  unfold xParam energy at *
  linarith only [a,b]

end Erdos1020.Slice
end
end FileTailField

/- Erdos1020General/JointMoment.lean -/
section FileJointMoment
/-! Marginals and first and second moments of the deleted label. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n r : ℕ} {c : Fin n → ℝ}
variable {f g : Row n → Row n → ℝ}

def diff (c : Fin n → ℝ) (X Y : Row n) := lin c X - lin c Y
def reduced (c : Fin n → ℝ) (x : ℝ) (X Y : Row n) := lin c X - x*diff c X Y

theorem JointAvg.mono (h : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, f X Y ≤ g X Y) :
    JointAvg r f ≤ JointAvg r g :=
  avg_mono fun X hx => avg_mono fun Y hy => h X hx Y hy

theorem JointAvg.congr (h : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, f X Y = g X Y) :
    JointAvg r f = JointAvg r g :=
  avg_congr fun X hx => avg_congr fun Y hy => h X hx Y hy

theorem JointAvg.add (r : ℕ) (f g : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => f X Y + g X Y) = JointAvg r f + JointAvg r g := by
  simp only [JointAvg,avg_add]

theorem JointAvg.sub (r : ℕ) (f g : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => f X Y - g X Y) = JointAvg r f - JointAvg r g := by
  simp only [JointAvg,avg_sub]

theorem JointAvg.scale (r : ℕ) (z : ℝ) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => z * f X Y) = z * JointAvg r f := by
  simp only [JointAvg,avg_mul_left]

theorem JointAvg.upper (r : ℕ) (f : Row n → ℝ) : JointAvg r (fun X _ => f X) = mean r f := by
  refine avg_congr fun X hx => avg_const (powersetCard_nonempty.mpr ?_) _
  rw [(mem_powersetCard.mp hx).2]
  exact Nat.sub_le _ _

theorem JointAvg.lower (hn : r ≤ n) (f : Row n → ℝ) :
    JointAvg r (fun _ Y => f Y) = mean (r-1) f := lower_identity hn f

theorem diff_erase (c : Fin n → ℝ) {X : Row n} {i : Fin n} (hi : i ∈ X) :
    diff c X (X.erase i) = c i := by
  rw [diff,lin,lin,sum_erase_eq_sub hi]
  ring

theorem JointAvg.deleted (hr : 1 ≤ r) (hn : r ≤ n) (f : ℝ → ℝ) (c : Fin n → ℝ) :
    JointAvg r (fun X Y => f (diff c X Y)) = (1/(n:ℝ)) * ∑ i, f (c i) := by
  have pos : (0:ℝ) < r := by positivity
  have e : JointAvg r (fun X Y => f (diff c X Y)) =
      (1/(r:ℝ)) * mean r (lin (fun i => f (c i))) := by
    unfold mean
    rw [← avg_mul_left]
    refine avg_congr fun X hx => ?_
    rw [delete_avg hr (mem_powersetCard.mp hx).2,lin,mul_comm (1/(r:ℝ)),← div_eq_mul_one_div]
    congr 1
    exact sum_congr rfl fun i hi => congrArg f (diff_erase c hi)
  rw [e,linear_mean hn,lin]
  field_simp

theorem inflation_pos (hr : 1 ≤ r) (hn : r < n) : 0 < inflation n r := by
  have a : (r:ℝ) < n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos (by linarith) (by linarith)

theorem inflate_kap (hr : 1 ≤ r) (hn : r < n) :
    inflation n r * kap n r = (r:ℝ)/n := by
  have a : (r:ℝ) < n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h : 0 < (n:ℝ)-1 := by linarith
  have h' : 0 < (n:ℝ)-r := by linarith
  unfold inflation kap
  field_simp

theorem deleted_square (hr : 1 ≤ r) (hn : r < n) (c : Fin n → ℝ) :
    JointAvg r (fun X Y => diff c X Y ^ 2) = 1/(r:ℝ) * inflation n r * variance r c := by
  rw [JointAvg.deleted hr hn.le (fun t => t^2),variance,← mul_assoc, mul_assoc (1/(r:ℝ)),
    inflate_kap hr hn]
  field_simp

end Erdos1020.Slice
end
end FileJointMoment

/- Erdos1020General/PointIncidence.lean -/
section FilePointIncidence
/-! Exact inclusion moments at a single label. The change of sampling
order relates the lower and lifted moments. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H f : Row n → ℝ} {Y : Row n}

def atLabel (i : Fin n) (X : Row n) : ℝ := if i ∈ X then 1 else 0
def site (r : ℕ) (f : Row n → ℝ) (i : Fin n) := ip r f (atLabel i)
def extensions (n r : ℕ) := (n:ℝ)-r+1

theorem atLabel_lin (i : Fin n) : atLabel i = lin (fun j => if j=i then 1 else 0) := by
  ext X
  simp [lin,atLabel]

theorem extensions_pos (hn : r ≤ n) : 0 < extensions n r := by
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast hn)) zero_lt_one

theorem Probability.site_range (p : Probability r f) (hn : r ≤ n) (i : Fin n) :
    0 ≤ site r f i ∧ site r f i ≤ (r:ℝ)/n := by
  have t := avg_coord (show r ≤ Fintype.card (Fin n) by simpa) i
  rw [Fintype.card_fin] at t
  refine ⟨div_nonneg (sum_nonneg fun X hx => mul_nonneg (p X hx).1 ?_) (Nat.cast_nonneg _),?_⟩
  · unfold atLabel
    split <;> norm_num
  rw [← t]
  refine avg_mono fun X hx => ?_
  unfold atLabel
  split
  · simpa using (p X hx).2
  simp

theorem site_eq (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) (i : Fin n) :
    site r f i = (r:ℝ)/n * mean r f + kap n r * coeff r f i := by
  simpa only [site,ip,dot,space,atLabel,mean,Fintype.card_fin] using
    avg_mul_coord hr (show r < Fintype.card (Fin n) by simpa) f i

theorem extend_label (hr : 1 ≤ r) (hn : r ≤ n) (hY : Y.card = r-1) (i : Fin n) :
    extend Y (atLabel i) = atLabel i Y + (1-atLabel i Y)/extensions n r := by
  have h : 1 ≤ Yᶜ.card := by rw [card_compl,Fintype.card_fin,hY]; omega
  have t : (Yᶜ.card:ℝ) = extensions n r := by
    rw [card_compl,Fintype.card_fin,hY,Nat.cast_sub (show r-1 ≤ n by omega),
      Nat.cast_sub hr,Nat.cast_one,extensions]
    ring
  have e : atLabel i Yᶜ = 1-atLabel i Y := by by_cases a : i ∈ Y <;> simp [atLabel,a]
  rw [atLabel_lin,extend_lin h,t,← atLabel_lin,e]

theorem site_lift (hr : 1 ≤ r) (hn : r ≤ n) (H : Row n → ℝ) (i : Fin n) :
    site r (nested (r-1) H) i = site (r-1) H i +
      (mean (r-1) H - site (r-1) H i)/extensions n r := by
  unfold site
  rw [adj_extend hr hn]
  unfold ip dot mean
  rw [← avg_sub,div_eq_mul_inv,← avg_mul_right,← avg_add]
  refine avg_congr fun Y hy => ?_
  dsimp only
  rw [extend_label hr hn (mem_powersetCard.mp hy).2]
  ring

theorem site_delete (hr : 1 ≤ r) (f : Row n → ℝ) (i : Fin n) :
    JointAvg r (fun X Y => f X * (atLabel i X-atLabel i Y)) = site r f i/r := by
  rw [site,ip,dot,div_eq_mul_inv,← avg_mul_right]
  refine avg_congr fun X hx => ?_
  rw [delete_avg hr (mem_powersetCard.mp hx).2,← div_eq_mul_inv]
  congr 1
  have a {j : Fin n} (hj : j ∈ X) :
      atLabel i X-atLabel i (X.erase j) = if j=i then 1 else 0 := by
    rw [atLabel_lin]
    exact diff_erase (fun z => if z=i then 1 else 0) hj
  rw [sum_congr rfl (fun j hj => congrArg (f X * ·) (a hj))]
  simp [atLabel]

theorem Pair.site_insert (p : Pair k r G H) (hr : 1 ≤ r) (hn : r ≤ n) (i : Fin n) :
    (mean (r-1) H-site (r-1) H i)/extensions n r ≤ site r (ind G) i / r := by
  have eq : JointAvg r (fun X Y => H Y * (atLabel i X-atLabel i Y)) =
      site r (nested (r-1) H) i - site (r-1) H i := by
    rw [show site (r-1) H i = JointAvg r (fun _ Y => H Y * atLabel i Y)
      from (JointAvg.lower hn _).symm]
    simp only [JointAvg,site,ip,dot,nested,mul_sub,avg_sub,avg_mul_right]
  rw [site_lift hr hn,add_sub_cancel_left] at eq
  rw [← eq,← site_delete hr]
  refine JointAvg.mono fun X hx Y hy => ?_
  obtain ⟨sub,sy⟩ := mem_powersetCard.mp hy
  have lower : H Y ≤ ind G X := by
    by_cases g : X ∈ G
    · simpa [ind,g] using (p.range Y).2
    have le : H Y ≤ 0 := le_of_not_gt fun h => g
      (completes_superset (G := G) (H := Positives H)
        (fun _ e _ v => p.insert (mem_filter.mp e).2 v) (mem_filter.mpr ⟨mem_univ _,h⟩) sub
        (by rw [sy,(mem_powersetCard.mp hx).2]; omega))
    simpa [ind,g] using le
  refine mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr ?_)
  by_cases a : i ∈ Y
  · simp [atLabel,a,sub a]
  simp [atLabel,a]
  split <;> norm_num

end Erdos1020.Slice
end
end FilePointIncidence

/- Erdos1020General/PointBounds.lean -/
section FilePointBounds
/-! Upper and lower inclusion estimates for T. The upper estimate
retains the improvement coming from a missing lower row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem weight_room (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    (r:ℝ) ≤ lowWeight k r * n := by
  have q : (k:ℝ)*r ≤ n := by
    exact_mod_cast (show k*r ≤ n by rw [Nat.succ_mul] at pop; omega)
  have e : (1:ℝ)/k ≤ lowWeight k r := point_share hk hr
  have t := mul_le_mul e q (by positivity) (low_pos hk hr).le
  rwa [show (1:ℝ)/k*((k:ℝ)*r) = r by field_simp] at t

theorem site_test (k r : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    site r (upperTest k r G H) i = upWeight k r * site r (ind G) i +
      lowWeight k r * site r (nested (r-1) H) i := by
  unfold site ip upperTest blend
  rw [EMC.Spec.add,scale,scale]

theorem Pair.site_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    (upWeight k r*r+lowWeight k r)*mean (r-1) H ≤
      extensions n r * site r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have w := weight_room hk hr pop
  have pos := extensions_pos hn.le
  have t := p.site_insert (by omega) hn.le i
  rw [div_le_div_iff₀ pos (by positivity)] at t
  have l := mul_le_mul_of_nonneg_left t (up_nonneg hk hr)
  have h : Probability (r-1) H := fun Y _ => p.range Y
  have z := (h.site_range ((Nat.sub_le r 1).trans hn.le) i).1
  rw [site_test,site_lift (by omega) hn.le]
  have e := mul_nonneg (sub_nonneg.mpr w) z
  have c := mul_div_cancel₀ (mean (r-1) H - site (r-1) H i) pos.ne'
  simp only [extensions,upWeight] at l c ⊢
  linarith only [l,e,congrArg (lowWeight k r * ·) c]

theorem Pair.site_upper (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    extensions n r * site r (upperTest k r G H) i ≤
      extensions n r * ((r:ℝ)/n) - lowWeight k r * (1-mean (r-1) H) := by
  have hn := (off_size hk hr pop).2.1
  have pos := extensions_pos hn.le
  have b := low_pos hk hr
  have f : Probability (r-1) H := fun Y _ => p.range Y
  have g : Probability r (ind G) := fun X _ => ind_range G X
  have h := (f.site_range ((Nat.sub_le r 1).trans hn.le) i).2
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at h
  have a := mul_le_mul_of_nonneg_left (g.site_range hn.le i).2
    (mul_nonneg pos.le (up_nonneg hk hr))
  have z := mul_le_mul_of_nonneg_left h
    (mul_nonneg b.le (sub_nonneg.mpr (by exact_mod_cast hn.le : (r:ℝ) ≤ n)))
  rw [site_test,site_lift (by omega) hn.le]
  have c := mul_div_cancel₀ (mean (r-1) H - site (r-1) H i) pos.ne'
  have nz : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have q : ((r:ℝ)-1)/n*((n:ℝ)-r) + 1 = extensions n r * ((r:ℝ)/n) := by
    unfold extensions
    field_simp
    ring
  simp only [extensions,upWeight] at a q c ⊢
  linarith only [a,z,congrArg (lowWeight k r * ·) q,congrArg (lowWeight k r * ·) c]

theorem Pair.site_min (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    ((r:ℝ)/n)*(upWeight k r*mean (r-1) H) ≤ site r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have e := p.site_lower hk hr pop i
  have f : Probability (r-1) H := fun Y _ => p.range Y
  have h := f.mean_range.1
  have t : extensions n r ≤ (n:ℝ) := by
    rw [extensions]
    linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  have b := mul_le_mul_of_nonneg_right t
    (mul_nonneg (by positivity : 0 ≤ (r:ℝ)/n) (mul_nonneg (up_nonneg hk hr) h))
  have nz : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← mul_assoc (n:ℝ),mul_div_cancel₀ _ nz.ne'] at b
  apply le_of_mul_le_mul_left _ (extensions_pos hn.le)
  linarith only [e,b,mul_nonneg (low_pos hk hr).le h]

end Erdos1020.Slice
end
end FilePointBounds

/- Erdos1020General/PointLabels.lean -/
section FilePointLabels
/-! The two point caps used for the power sums in the moment system. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H f : Row n → ℝ} {a b : ℝ}

def siteMean (r : ℕ) (f : Row n → ℝ) (i : Fin n) :=
  site r f i / ((r:ℝ)/n)

def siteScale (n r : ℕ) := (n:ℝ)/extensions n r

theorem label_formula (hr : 1 ≤ r) (hn : r < n)
    (k : ℕ) (G : Family n) (H : Row n → ℝ) (i : Fin n) :
    let T := upperTest k r G H
    label k r G H i = inflation n r * (siteMean r T i - mean r T) / lowWeight (k+1) r := by
  have nz : 0 < n := by omega
  have pos : 0 < (r:ℝ)/n := by positivity
  dsimp only [siteMean]
  rw [site_eq hr hn,← inflate_kap hr hn,label,price,← show
    upperTest k r G H = blend r G H (upWeight k r) (lowWeight k r) from rfl]
  congr 1
  have u := inflation_pos hr hn
  have v := kap_pos_nat hr hn
  field_simp
  ring

theorem siteMean_range (p : Probability r f) (hr : 1 ≤ r) (hn : r ≤ n) (i : Fin n) :
    0 ≤ siteMean r f i ∧ siteMean r f i ≤ 1 := by
  have a : 0 < n := by omega
  have h := p.site_range hn i
  exact ⟨div_nonneg h.1 (by positivity), (div_le_iff₀ (by positivity)).mpr (by simpa using h.2)⟩

theorem Pair.siteMean_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    (upWeight k r + lowWeight k r*(1/(r:ℝ))) * mean (r-1) H * siteScale n r ≤
      siteMean r (upperTest k r G H) i := by
  have hn := (off_size hk hr pop).2.1
  have nz : 0 < n := by omega
  have d := extensions_pos hn.le
  have h := p.site_lower hk hr pop i
  rw [siteMean,siteScale,le_div_iff₀ (by positivity)]
  field_simp
  linarith only [h]

theorem Pair.siteMean_upper (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    siteMean r (upperTest k r G H) i ≤
      1 - lowWeight k r * (1/(r:ℝ)) * (1-mean (r-1) H) * siteScale n r := by
  have hn := (off_size hk hr pop).2.1
  have nz : 0 < n := by omega
  have d := extensions_pos hn.le
  have h := p.site_upper hk hr pop i
  rw [siteMean,siteScale,div_le_iff₀ (by positivity)]
  field_simp at h ⊢
  linarith only [h]

theorem Pair.point_caps (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (i : Fin n) :
    let f := inflation n r
    let B := lowWeight k r
    let mu := mean r (upperTest k r G H)
    let h := mean (r-1) H
    let b := lowWeight (k+1) r
    let a := upWeight k r;
    -(f*(mu-(a+B*(1/(r:ℝ)))*h*siteScale n r)/b) ≤ label k r G H i ∧
    label k r G H i ≤ f*(1-mu)/b-f*B*(1/(r:ℝ))*(1-h)*siteScale n r/b := by
  have hn := (off_size hk hr pop).2.1
  have d := inflation_pos (by omega) hn
  have b := low_pos (by omega : 2 ≤ k+1) hr
  dsimp only
  rw [label_formula (by omega) hn]
  constructor
  · rw [← neg_div,div_le_div_iff_of_pos_right b]
    linarith only [mul_le_mul_of_nonneg_left (p.siteMean_lower hk hr pop i) d.le]
  rw [← sub_div,div_le_div_iff_of_pos_right b]
  linarith only [mul_le_mul_of_nonneg_left (p.siteMean_upper hk hr pop i) d.le]

end Erdos1020.Slice
end
end FilePointLabels

/- Erdos1020General/TailLabels.lean -/
section FileTailLabels
/-! A uniform absolute bound on the individual coefficients when
both parameters are large and v ≤ 1/16. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem OnLine.mean_interval (p : OnLine (k+1) r G H) (hk : 3 ≤ k)
    (hr : 3 ≤ r) (hn : r ≤ n) :
    upWeight k r ≤ mean r (upperTest k r G H) ∧
    mean r (upperTest k r G H) ≤ upWeight (k+1) r := by
  have a := (p.gap_prob (by omega)).mean_range
  rw [gap_mean hn] at a
  have b : 0 ≤ lowWeight k r - lowWeight (k+1) r :=
    le_trans (by positivity) (Weights.delta (by omega) (by omega))
  rw [p.test_average hn]
  exact ⟨le_add_of_nonneg_right (mul_nonneg b (sub_nonneg.mpr a.2)),
    by unfold upWeight; linarith only [mul_nonneg b a.1]⟩

theorem Obstruction.small_labels (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) (i : Fin n) : |label k r G H i| ≤ 209/200 := by
  have s : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size s t pop).2.1
  have nz : 0 < n := by omega
  obtain ⟨bl,_,bu⟩ := corner_weights hk hr
  have h := (p.small_rates hk hr pop ls small).2.2.2
  have siteMin : upWeight k r * mean (r-1) H ≤ siteMean r (upperTest k r G H) i := by
    rw [siteMean,le_div_iff₀ (by positivity),mul_comm]
    exact p.site_min s t pop i
  have lower : (623/1000)*(607/1000) ≤ siteMean r (upperTest k r G H) i :=
    le_trans (mul_le_mul (by unfold upWeight; linarith only [bu] : 623/1000 ≤ upWeight k r)
      h (by norm_num) (up_nonneg s t)) siteMin
  have cap := (siteMean_range (p.blend_prob t k s) (by omega : 1 ≤ r) hn.le i).2
  obtain ⟨mu,ma⟩ := p.mean_interval (by omega) (by omega) hn.le
  unfold upWeight at mu ma
  have b := low_pos (by omega : 2 ≤ k+1) t
  have f := inflation_pos (by omega) hn
  have g := corner_inflation hk hr pop
  have d := Weights.delta_cap (by omega : 4 ≤ k) t
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv24 hk) 2) b.le
  rw [label_formula (by omega) hn,abs_le,le_div_iff₀ b,div_le_iff₀ b]
  constructor
  · have e : mean r (upperTest k r G H) - siteMean r (upperTest k r G H) i ≤ 3/10 :=
      by linarith only [ma,bl,lower]
    linarith only [bl,mul_le_mul e g f.le (by norm_num)]
  have l : siteMean r (upperTest k r G H) i - mean r (upperTest k r G H) ≤
      (1+(1/24)^2)*lowWeight (k+1) r := by linarith only [cap,mu,d,u]
  linarith only [mul_le_mul l g f.le (by positivity),b]

theorem Obstruction.deleted_bound (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    JointAvg r (fun X Y => diff (label k r G H) X Y ^ 2) ≤ 3/1000 := by
  have hn := (off_size (by omega : 2 ≤ k) (by omega : 2 ≤ r) pop).2.1
  have f := inflation_pos (by omega) hn
  have v := p.energy_pos (by omega) (by omega) pop ls
  rw [deleted_square (by omega) hn]
  refine le_trans (mul_le_mul (mul_le_mul (inv24 hr) (corner_inflation hk hr pop)
    f.le (by norm_num)) small v.le (by norm_num)) ?_
  norm_num

end Erdos1020.Slice
end
end FileTailLabels
