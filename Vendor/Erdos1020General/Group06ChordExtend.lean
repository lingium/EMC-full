module

public import Vendor.Erdos1020General.ChordOutside
public import Vendor.Erdos1020General.Group02SliceStars

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/ChordExtend.lean -/
section FileChordExtend
/-! Conditional expectations off a lower row. The sampled singleton can
be drawn before or after a disjoint upper row. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {Y : Row n}

def extend (Y : Row n) (f : Row n → ℝ) :=
  avg (layer 1 Yᶜ) (fun I => f (Y ∪ I))

def secondField (r : ℕ) (H : Row n → ℝ) (X : Row n) :=
  (mean (r-1) H - K r univ (nested (r-1) H) X) / rate n r

def LowerLocalizes (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ∀ Y, 0 < H Y →
    1/(k:ℝ) / (rate n r * lowWeight (k+1) r) *
      (upWeight k r - mean (r-1) H + rate n r * extend Y (secondField r H))
        ≤ extend Y (slack k r G H)

theorem outside_union (Y I : Row n) : univ \ (Y ∪ I) = Yᶜ \ I := by
  ext x
  simp [not_or]

theorem extend_K (h : 1+r ≤ Yᶜ.card) (f : Row n → ℝ) :
    extend Y (K r univ f) = K r univ f Y := by
  unfold extend K
  simp_rw [outside_union]
  exact avg_disj_marginal Yᶜ 1 r h f

theorem extend_affine (h : 1+r ≤ Yᶜ.card) (f : Row n → ℝ) (a b : ℝ) :
    extend Y (fun X => (a - K r univ f X)/b) = (a - K r univ f Y)/b := by
  rw [← extend_K h f]
  unfold extend
  have ne : (layer 1 Yᶜ).Nonempty := powersetCard_nonempty.mpr (by omega)
  simp_rw [div_eq_mul_inv]
  rw [avg_mul_right,avg_sub,avg_const ne]

theorem Pair.off_size_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (hy : 0 < H Y) : Yᶜ.card = k*r ∧ 1+r ≤ Yᶜ.card := by
  have card : Y.card = r-1 := p.pos_uniform Y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  rw [card_compl,Fintype.card_fin,card,pop,Nat.succ_mul]
  have : 1+r ≤ k*r := by nlinarith
  omega

theorem Pair.lower_localizes (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) : LowerLocalizes k r G H := by
  intro Y hy
  have room := (p.off_size_lower hk hr pop hy).2
  have c : r ≤ Yᶜ.card := by omega
  have pos := rate_pos hr (off_size hk hr pop).2.1
  have lb := low_pos (by omega : 2 ≤ k+1) hr
  have h := p.off_lower hk hr pop ls Y hy
  unfold LowerBound at h
  unfold secondField slack
  rw [extend_affine room,extend_affine room,K_test c,K_nested (S := univ) (X := Y) c,
    mul_div_cancel₀ _ pos.ne',div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right (mul_pos pos lb)).mpr (by linarith only [h])

theorem weighted_extend (room : 1+r ≤ Yᶜ.card) (u : Fin n → ℝ) (f : Row n → ℝ) :
    (avg (layer 1 Yᶜ) fun I => lin u I * K r univ f (Y ∪ I)) =
      avg (layer r Yᶜ) (fun Z => f Z * ((lin u Yᶜ - lin u Z) / (Yᶜ.card-r:ℕ))) := by
  have e := avg_disj_comm Yᶜ 1 r (fun I Z => lin u I * f Z)
  simp only [avg_mul_left,avg_mul_right] at e
  unfold K
  simp_rw [outside_union]
  rw [e]
  apply avg_congr
  intro Z hZ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hZ
  have card : (Yᶜ \ Z).card = Yᶜ.card-r := by rw [card_sdiff_of_subset sub,sz]
  have big : 1 ≤ (Yᶜ \ Z).card := by omega
  have sum : lin u (Yᶜ \ Z) = lin u Yᶜ - lin u Z := by
    exact eq_sub_of_add_eq (sum_sdiff sub)
  rw [EMC.Spec.restricted_lin _ big, card,sum, Nat.cast_one]
  ring

end Erdos1020.Slice
end
end FileChordExtend

/- Erdos1020General/ChordCoupling.lean -/
section FileChordCoupling
/-! Change the order of sampling an upper row and a lower subrow.
The auxiliary singleton is uniform on the unused points of the lower row. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {α : Type*} [DecidableEq α] {s : Finset α} {n t r : ℕ}

def JointAvg (r : ℕ) (f : Row n → Row n → ℝ) :=
  avg (space r (Fin n)) fun X => avg (layer (r-1) X) (f X)

def Couples (n r : ℕ) : Prop :=
  ∀ f : Row n → Row n → ℝ,
    JointAvg r f = avg (space (r-1) (Fin n)) (fun Y => extend Y (fun X => f X Y))

theorem complement (h : r+t = s.card) (f : Finset α → ℝ) :
    avg (layer r s) (fun X => f (s \ X)) = avg (layer t s) f := by
  rw [← avg_disj_marginal _ _ _ h.le]
  refine avg_congr fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have e : (s \ X).card = t := by rw [card_sdiff_of_subset sub,sz]; omega
  rw [← e,layer,powersetCard_self,avg,sum_singleton,card_singleton,Nat.cast_one,div_one]

theorem couples (hr : 1 ≤ r) (hn : r ≤ n) : Couples n r := by
  intro f
  let S := (univ : Finset (Fin n))
  have sz : n-r+r = S.card := by simp [S, Nat.sub_add_cancel hn]
  have e := avg_disj_comm S (n-r) (r-1) (fun C Y => f (S \ C) Y)
  unfold JointAvg space
  rw [← complement sz (fun X => avg (layer (r-1) X) (f X)), e]
  refine avg_congr fun Y hy => ?_
  have size := (mem_powersetCard.mp hy).2
  have cap : 1 + (n-r) = (S \ Y).card := by
    rw [card_sdiff_of_subset (subset_univ Y),size,card_univ,Fintype.card_fin]; omega
  rw [← complement cap]
  apply avg_congr
  intro I _
  have split : S \ ((S \ Y) \ I) = Y ∪ I := by
    ext x
    by_cases h : x ∈ Y <;> simp [S,h]
  rw [split]

theorem adj_extend (hr : 1 ≤ r) (hn : r ≤ n) (H f : Row n → ℝ) :
    ip r (nested (r-1) H) f = ip (r-1) H (fun Y => extend Y f) := by
  have h := couples hr hn (fun X Y => H Y * f X)
  unfold JointAvg extend at h
  simp only [avg_mul_right,avg_mul_left] at h
  exact h

theorem lower_identity (hn : r ≤ n) (H : Row n → ℝ) :
    mean r (nested (r-1) H) = mean (r-1) H :=
  avg_inc_marginal (by simpa using hn : r ≤ (univ : Finset (Fin n)).card) (Nat.sub_le r 1) H

theorem extend_constant {Y : Row n} (room : 1 ≤ Yᶜ.card) (a : ℝ) :
    extend Y (fun _ => a) = a := avg_const (powersetCard_nonempty.mpr room) a

theorem extend_lin {Y : Row n} (room : 1 ≤ Yᶜ.card) (c : Fin n → ℝ) :
    extend Y (lin c) = lin c Y + lin c Yᶜ / Yᶜ.card := by
  have e : extend Y (lin c) = avg (layer 1 Yᶜ) (fun I => lin c Y + lin c I) := by
    apply avg_congr
    intro I hI
    have d := subset_compl_iff_disjoint_left.mp (mem_powersetCard.mp hI).1
    exact sum_union d
  rw [e,avg_add,avg_const (powersetCard_nonempty.mpr room),EMC.Spec.restricted_lin _ room,
    Nat.cast_one,one_div,div_eq_inv_mul]

theorem off_conditional {k : ℕ} {G : Family n} {H : Row n → ℝ}
    (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (q : Row n → ℝ) (hq : ∀ Y, 0 ≤ q Y) :
    0 ≤ JointAvg r (fun X Y => H Y * q Y * (slack k r G H X -
      1/(k:ℝ) / (rate n r * lowWeight (k+1) r) *
        (upWeight k r - mean (r-1) H + rate n r * secondField r H X))) := by
  rw [couples (by omega : 1 ≤ r) (off_size hk hr pop).2.1.le]
  refine div_nonneg (sum_nonneg fun Y _ => ?_) (Nat.cast_nonneg _)
  unfold extend
  rw [avg_mul_left]
  by_cases hy : 0 < H Y
  · have h := p.lower_localizes hk hr pop ls Y hy
    have cap : 1 ≤ Yᶜ.card := le_trans (Nat.le_add_right _ _) (p.off_size_lower hk hr pop hy).2
    rw [avg_sub,avg_mul_left,avg_add,avg_const (powersetCard_nonempty.mpr cap),avg_mul_left]
    exact mul_nonneg (mul_nonneg hy.le (hq _)) (sub_nonneg.mpr h)
  have he := le_antisymm (le_of_not_gt hy) (p.range Y).1
  simp [he]

end Erdos1020.Slice
end
end FileChordCoupling

/- Erdos1020General/ChordTransport.lean -/
section FileChordTransport
/-! Conditional exchange. Once the lower row and the disjoint upper
row have been drawn, the inserted point is uniform on the unused points.
All test functions and label weights in this module are arbitrary. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n r : ℕ} {Y : Row n}

def Transport (n r : ℕ) : Prop :=
  ∀ (u : Fin n → ℝ) (Q f : Row n → ℝ),
    ((n-(r-1)-r:ℕ):ℝ) * JointAvg r
      (fun X Y => Q Y * (lin u X - lin u Y) * K r univ f X) =
    ip (r-1) (fun Y => Q Y * (lin u univ - lin u Y)) (K r univ f) -
      ip (r-1) Q (K r univ (fun Z => f Z * lin u Z))

theorem spare (hr : 1 ≤ r) (hn : 2*r ≤ n) (hy : Y ∈ space (r-1) (Fin n)) :
    1+r ≤ Yᶜ.card ∧ Yᶜ.card-r = n-(r-1)-r := by
  rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hy).2]
  omega

theorem conditional_transport (room : 1+r ≤ Yᶜ.card) (u : Fin n → ℝ)
    (a : ℝ) (f : Row n → ℝ) :
    ((Yᶜ.card-r:ℕ):ℝ) * extend Y (fun X => a * (lin u X - lin u Y) * K r univ f X) =
    a * (lin u univ - lin u Y) * K r univ f Y -
      a * K r univ (fun Z => f Z * lin u Z) Y := by
  have pos : (0:ℝ) < (Yᶜ.card-r:ℕ) := by exact_mod_cast (show 0 < Yᶜ.card-r by omega)
  have e : extend Y (fun X => a * (lin u X - lin u Y) * K r univ f X) =
      avg (layer 1 Yᶜ) (fun I => a * (lin u I * K r univ f (Y ∪ I))) := by
    refine avg_congr fun I hI => ?_
    have d := subset_compl_iff_disjoint_left.mp (mem_powersetCard.mp hI).1
    dsimp only
    rw [show lin u (Y ∪ I) = lin u Y + lin u I from sum_union d,add_sub_cancel_left,mul_assoc]
  have sum : lin u Yᶜ = lin u univ - lin u Y := sum_outside u Y
  rw [e,avg_mul_left,weighted_extend room u f,sum]
  change _ = _ * avg (layer r Yᶜ) f -
    a * avg (layer r Yᶜ) (fun Z => f Z * lin u Z)
  rw [← mul_assoc, ← avg_mul_left, ← avg_mul_left, ← avg_mul_left, ← avg_sub]
  refine avg_congr fun Z _ => ?_
  field_simp

theorem transport (hr : 1 ≤ r) (hn : 2*r ≤ n) : Transport n r := by
  intro u Q f
  rw [couples hr (by omega : r ≤ n)]
  unfold ip EMC.Spec.dot
  rw [← avg_mul_left, ← avg_sub]
  refine avg_congr fun Y hy => ?_
  obtain ⟨room,e⟩ := spare hr hn hy
  rw [← e]
  exact conditional_transport room u (Q Y) f

theorem joint_K (hr : 1 ≤ r) (hn : 2*r ≤ n) (Q f : Row n → ℝ) :
    JointAvg r (fun X Y => Q Y * K r univ f X) =
      ip (r-1) Q (K r univ f) := by
  rw [couples hr (by omega : r ≤ n)]
  refine avg_congr fun Y hy => ?_
  unfold extend
  rw [avg_mul_left]
  exact congrArg (Q Y * ·) (extend_K (spare hr hn hy).1 f)

theorem weighted_nested (hr : 1 ≤ r) (hn : 2*r ≤ n) (Q f : Row n → ℝ) :
    ip r (nested (r-1) Q) (K r univ f) = ip (r-1) Q (K r univ f) := by
  rw [adj_extend hr (by omega : r ≤ n)]
  exact avg_congr fun _ hy => congrArg (_ * ·) (extend_K (spare hr hn hy).1 f)

end Erdos1020.Slice
end
end FileChordTransport

/- Erdos1020General/ChordTransfer.lean -/
section FileChordTransfer
/-! Separating the mean and the centered disjoint field in a boundary
contraction. We first keep the whole upper function arbitrary. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n r : ℕ}

def Transferred (n r : ℕ) : Prop :=
  ∀ (u : Fin n → ℝ) (Q f : Row n → ℝ),
    ((n-(r-1)-r:ℕ):ℝ) * JointAvg r
      (fun X Y => Q Y * (lin u X - lin u Y) * K r univ f X) =
    JointAvg r (fun X Y => Q Y * (lin u univ - lin u Y) * K r univ f X) -
    mean (r-1) Q * mean r (fun Z => f Z * lin u Z) +
    rate n r * ip r (secondField r Q) (fun Z => f Z * lin u Z)

theorem second_eq (hn : r ≤ n) (Q : Row n → ℝ) :
    secondField r Q = D r (nested (r-1) Q) := by
  ext X
  rw [D,Fintype.card_fin,ratio_one,lower_identity hn]
  rfl

theorem upper_to_lower (hr : 1 ≤ r) (hn : 2*r ≤ n) (Q f : Row n → ℝ) :
    ip (r-1) Q (K r univ f) = mean (r-1) Q * mean r f -
      rate n r * ip r (secondField r Q) f := by
  have pos : 0 < rate n r := div_pos (by positivity)
    (by exact_mod_cast (show 0 < n-r by omega))
  rw [← weighted_nested hr hn]
  unfold ip space
  rw [comm _ _ (K r univ f), dotK]
  unfold dot secondField mean
  simp only [← avg_mul_left,← avg_sub,space]
  refine avg_congr fun X _ => ?_
  field_simp
  ring

theorem transferred (hr : 1 ≤ r) (hn : 2*r ≤ n) : Transferred n r := by
  intro u Q f
  rw [transport hr hn u Q f,
    ← joint_K hr hn (fun Y => Q Y * (lin u univ - lin u Y)) f,
    upper_to_lower hr hn]
  ring

theorem arbitrary_linear (hr : 1 ≤ r) (hn : r < n) (T : Row n → ℝ) (u : Fin n → ℝ) :
    ip r T (lin u) =
    (r:ℝ) / n * mean r T * lin u univ + kap n r * ∑ i, u i * coeff r T i := by
  have size : r < Fintype.card (Fin n) := by simpa
  unfold ip mean dot space
  rw [avg_mul_lin_sum]
  simp_rw [avg_mul_coord hr size, Fintype.card_fin, mul_add, sum_add_distrib,
    ← sum_mul, lin, mul_sum]
  congr 1
  · rw [← mul_sum]; ring
  exact sum_congr rfl fun i _ => by ring

theorem linear_mean (hn : r ≤ n) (u : Fin n → ℝ) :
    mean r (lin u) = (r:ℝ) / n * lin u univ := by
  have h := avg_mul_lin_sum r (fun _ : Row n => (1:ℝ)) u
  unfold mean space lin
  simpa only [one_mul,mul_one,avg_coord (show r ≤ Fintype.card (Fin n) by simpa),
    Fintype.card_fin,← sum_mul, mul_comm,lin] using h

end Erdos1020.Slice
end
end FileChordTransfer

/- Erdos1020General/ChordContraction.lean -/
section FileChordContraction
/-! Boundary contraction for an arbitrary label weight. Taking u i = c i ^ l
and Q Y = H Y times any product of power sums gives the contraction used
in the moment system, before the division by the number of spare labels. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def charge (k r : ℕ) (G : Family n) (H : Row n → ℝ) (Z : Row n) :=
  (upWeight k r - upperTest k r G H Z) / (rate n r * lowWeight (k+1) r)

def avgSlack (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  (upWeight k r - mean r (upperTest k r G H)) / (rate n r * lowWeight (k+1) r)

def mixed (k r : ℕ) (G : Family n) (H Q : Row n → ℝ) (u : Fin n → ℝ) :=
  ip r (secondField r Q)
    (fun Z => (upWeight k r - upperTest k r G H Z) * lin u Z) / lowWeight (k+1) r

def Contraction (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop :=
  ∀ (u : Fin n → ℝ) (Q : Row n → ℝ),
    ((n-(r-1)-r:ℕ):ℝ) * JointAvg r
      (fun X Y => Q Y * (lin u X - lin u Y) * slack k r G H X) =
    JointAvg r (fun X Y => Q Y * (lin u univ - lin u Y) * slack k r G H X) -
    mean (r-1) Q * (avgSlack k r G H * ((r:ℝ) / n) * lin u univ -
        kap n r * (∑ i, u i * label k r G H i) / rate n r) + mixed k r G H Q u

theorem charge_K (hn : 2*r ≤ n) {X : Row n} (hx : X ∈ space r (Fin n)) :
    K r univ (charge k r G H) X = slack k r G H X := by
  have room : r ≤ (univ \ X).card := by
    rw [card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp hx).2,
      card_univ,Fintype.card_fin]; omega
  unfold charge slack K
  simp only [div_eq_mul_inv,avg_mul_right,avg_sub,avg_const (powersetCard_nonempty.mpr room)]

theorem charge_product (hn : 2*r ≤ n) (W : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => W X Y * K r univ (charge k r G H) X) =
      JointAvg r (fun X Y => W X Y * slack k r G H X) :=
  avg_congr fun _ hx => avg_congr fun _ _ => congrArg (_ * ·) (charge_K hn hx)

theorem charge_mean (hr : 1 ≤ r) (hn : r < n)
    (G : Family n) (H : Row n → ℝ) (k : ℕ) (u : Fin n → ℝ) :
    mean r (fun Z => charge k r G H Z * lin u Z) =
      avgSlack k r G H * ((r:ℝ) / n) * lin u univ -
        kap n r * (∑ i, u i * label k r G H i) / rate n r := by
  have av : mean r (fun Z => charge k r G H Z * lin u Z) =
      (upWeight k r * mean r (lin u) - ip r (upperTest k r G H) (lin u)) /
        (rate n r * lowWeight (k+1) r) := by
    unfold charge ip dot mean
    simp only [div_mul_eq_mul_div]
    rw [← avg_mul_left,← avg_sub,div_eq_mul_inv,← avg_mul_right]
    exact avg_congr fun _ _ => by simp only [div_eq_mul_inv, sub_mul]
  rw [av,linear_mean hn.le,arbitrary_linear hr hn,avgSlack]
  have la : ∑ i, u i * label k r G H i =
      (∑ i, u i * coeff r (upperTest k r G H) i) / lowWeight (k+1) r := by
    simp only [label,price,upperTest,← mul_div_assoc,← sum_div]
  rw [la]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem charge_mixed (hr : 2 ≤ r) (hn : r < n) (Q : Row n → ℝ) (u : Fin n → ℝ) :
    rate n r * ip r (secondField r Q) (fun Z => charge k r G H Z * lin u Z) =
      mixed k r G H Q u := by
  unfold mixed ip dot charge
  rw [← avg_mul_left,div_eq_mul_inv,← avg_mul_right]
  refine avg_congr fun X _ => ?_
  dsimp only
  have h := rate_pos hr hn
  rw [div_eq_mul_inv,mul_inv]
  field_simp

theorem contraction (hr : 2 ≤ r) (hn : 2*r ≤ n) : Contraction k r G H := by
  intro u Q
  have pos : 1 ≤ r := by omega
  have size : r < n := by omega
  have h := transferred pos hn u Q (charge k r G H)
  rw [charge_product hn (fun X Y => Q Y * (lin u X - lin u Y)),
    charge_product hn (fun _ Y => Q Y * (lin u univ - lin u Y)),
    charge_mean pos size, charge_mixed hr size] at h
  exact h

end Erdos1020.Slice
end
end FileChordContraction

/- Erdos1020General/ChordFlux.lean -/
section FileChordFlux
/-! The boundary moment at parameter r is exactly the total signed
flux. Monotonicity makes its symmetrization nonnegative. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H U : Row n → ℝ} {c : Fin n → ℝ}

def moment (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) (a : ℝ) :=
  JointAvg r (fun X Y => H Y * (lin c X - a * (lin c X - lin c Y)) * U X)

def deleted (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) :=
  JointAvg r (fun X Y => H Y * (lin c X - lin c Y) * U X)

def variance (r : ℕ) (c : Fin n → ℝ) := kap n r * ∑ i, c i ^ 2

theorem variance_eq (hr : 1 ≤ r) (hn : r < n) (hc : ∑ i, c i = 0) :
    variance r c = mean r (fun X => lin c X ^ 2) := by
  simpa only [variance, mean, space, Fintype.card_fin] using
    (avg_lin_sq hr (show r < Fintype.card (Fin n) by simpa) hc).symm

theorem delete_avg {X : Row n} (hr : 1 ≤ r) (hx : X.card = r) (q : Row n → ℝ) :
    avg (layer (r-1) X) q = (∑ i ∈ X, q (X.erase i)) / r := by
  rw [← complement (show 1+(r-1) = X.card by omega),layer,powersetCard_one,avg,
    card_map,hx,sum_map]
  simp [sdiff_singleton_eq_erase]

theorem flux_eq (hr : 1 ≤ r) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) :
    moment r H c U r = avg (space r (Fin n)) fun X =>
        (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j) / r := by
  refine avg_congr fun X hx => ?_
  have h := (mem_powersetCard.mp hx).2
  rw [delete_avg hr h]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have e : lin c X - lin c (X.erase i) = c i := by
    unfold lin
    rw [sum_erase_eq_sub hi]
    ring
  dsimp only
  rw [e]
  unfold flux lin
  rw [← mul_sum, ← mul_sum, sum_sub_distrib,sum_const,nsmul_eq_mul,h]
  ring

theorem Pair.moment_nonneg (p : Pair k r G H) (hr : 1 ≤ r)
    (hc : Antitone c) (hu : ∀ X ∈ G, 0 ≤ U X) :
    0 ≤ moment r H c U r := by
  rw [flux_eq hr]
  refine div_nonneg (sum_nonneg fun X _ => div_nonneg ?_ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  rw [symmetrize X (fun i j => U X * flux H c X i j)]
  refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
  rw [← mul_add, mul_div_assoc]
  exact p.with_field hc hu hi hj

theorem moment_affine (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) (a : ℝ) :
    moment r H c U a = moment r H c U 0 - a * deleted r H c U := by
  unfold moment deleted JointAvg
  simp only [← avg_mul_left,← avg_sub]
  exact avg_congr fun _ _ => avg_congr fun _ _ => by ring

theorem neg_lower (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ)
    (hc : ∑ i, c i = 0) :
    JointAvg r (fun X Y => H Y * (lin c univ - lin c Y) * U X) =
      deleted r H c U - moment r H c U 0 := by
  unfold moment deleted JointAvg
  rw [← avg_sub]
  refine avg_congr fun _ _ => ?_
  rw [← avg_sub]
  refine avg_congr fun _ _ => ?_
  dsimp only
  rw [show lin c univ = 0 from hc]
  ring

end Erdos1020.Slice
end
end FileChordFlux

/- Erdos1020General/ChordFirstIdentity.lean -/
section FileChordFirstIdentity
/-! The boundary identity for the first projection. Here k denotes
the number of remaining rows after an upper row has been removed. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def FirstIdentity (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop :=
  let c := label k r G H
  let U := slack k r G H
  let x := 1/(k:ℝ)
  moment r H c U x =
    (1-x) * moment r H c U r +
    (1-x*(1/(r:ℝ))) * mean (r-1) H * variance r c +
    x * mixed k r G H H c

theorem spare_count (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    ((n-(r-1)-r:ℕ):ℝ) = ((k:ℝ)-1)*r := by
  have cap : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  rw [Nat.succ_mul] at pop
  rw [show n-(r-1)-r = k*r-r by omega,Nat.cast_sub cap,Nat.cast_mul]
  ring

theorem inverse_rate (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    1/(k:ℝ) / rate n r = 1 - 1/(k:ℝ)*(1/(r:ℝ)) := by
  have cap : r ≤ k*r := by simpa using Nat.mul_le_mul_right r (show 1 ≤ k by omega)
  have kp : (0:ℝ) < k := by positivity
  have rp : (0:ℝ) < r := by positivity
  rw [rate,(off_size hk hr pop).1,Nat.cast_sub (show 1 ≤ k*r by omega),Nat.cast_mul,Nat.cast_one]
  field_simp

theorem label_zero (k r : ℕ) (G : Family n) (H : Row n → ℝ) :
    ∑ i, label k r G H i = 0 := price_sum _ _ _ _ _ _

theorem deleted_first (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (G : Family n) (H : Row n → ℝ) :
    let c := label k r G H
    let U := slack k r G H
    ((k:ℝ)-1)*r * deleted r H c U =
      deleted r H c U - moment r H c U 0 +
      mean (r-1) H * (variance r c / rate n r) + mixed k r G H H c := by
  let c := label k r G H
  have hz : ∑ i, c i = 0 := label_zero k r G H
  have id := contraction (k := k) (G := G) (H := H) hr (off_size hk hr pop).2.2 c H
  rw [spare_count hk hr pop,neg_lower r H c _ hz,show lin c univ = 0 from hz,
    mul_zero,zero_sub,mul_neg,sub_neg_eq_add] at id
  simp only [variance,sq]
  exact id

theorem first_identity (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    FirstIdentity k r G H := by
  have h := deleted_first hk hr pop G H
  have kp : (0:ℝ) < k := by positivity
  unfold FirstIdentity
  dsimp only at h ⊢
  rw [moment_affine _ _ _ _ (1/(k:ℝ)),moment_affine _ _ _ _ (r:ℝ),← inverse_rate hk hr pop]
  field_simp [show rate n r ≠ 0 from (rate_pos hr (off_size hk hr pop).2.1).ne'] at h ⊢
  linarith only [h]

theorem Pair.first_lower (p : Pair (k+1) r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    let c := label k r G H
    let U := slack k r G H
    let x := 1/(k:ℝ)
    (1-x*(1/(r:ℝ))) * mean (r-1) H * variance r c +
      x * mixed k r G H H c ≤ moment r H c U x := by
  have eq := first_identity (G := G) (H := H) hk hr pop
  have pos := p.ordered hr (off_size hk hr pop).2.1 (up_nonneg hk hr)
    (low_pos hk hr).le (low_pos (by omega : 2 ≤ k+1) hr).le
  have nn := p.moment_nonneg (U := slack k r G H) (by omega : 1 ≤ r) pos
    (fun X hx => (p.localizes hk hr pop ls X hx).1)
  have cap : 0 ≤ 1 - 1/(k:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) (by exact_mod_cast (show 1 ≤ k by omega)) |>.trans (by norm_num))
  dsimp only [FirstIdentity] at eq
  dsimp only
  rw [eq,add_assoc]
  exact le_add_of_nonneg_left (mul_nonneg cap nn)

end Erdos1020.Slice
end
end FileChordFirstIdentity

/- Erdos1020General/ShiftOrientation.lean -/
section FileShiftOrientation
/-! A moved edge fixes the orientation of all ambiguous pairs.
This uses just the one-step membership rules for singleton compression. -/

namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n t : ℕ} {F : Family n} {a X W : Finset (Fin n)} {i j : Fin n}

lemma unchanged (ha : a ∈ F) (off : j ∉ a) : a ∈ 𝓒 {i} {j} F := by
  apply UV.mem_compression.mpr
  exact .inl ⟨ha,by rwa [UV.compress,ite_eq_right (fun h => off (singleton_subset_iff.mp h.2))]⟩

lemma retained (ha : a ∈ 𝓒 {i} {j} F) (off : i ∉ a) : a ∈ F := by
  by_contra no
  exact off (singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem ha no))

lemma was_moved (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a) (out : insert i (a.erase j) ∉ F) :
    a ∉ 𝓒 {i} {j} F ∧ insert i (a.erase j) ∈ 𝓒 {i} {j} F := by
  rw [← slide hj hi] at out ⊢
  refine ⟨?_,UV.compress_mem_compression ha⟩
  intro h
  rcases UV.mem_compression.mp h with h | h
  · exact out h.2
  exact h.1 ha

lemma previous (ix : i ∉ X) (m : insert i X ∈ 𝓒 {i} {j} F) (out : insert i X ∉ F) :
    insert j X ∈ F := by
  obtain ⟨Y,hy,e⟩ := (UV.mem_compression.mp m).resolve_left (fun h => out h.1) |>.2
  have move : Disjoint ({i} : Finset (Fin n)) Y ∧ ({j} : Finset (Fin n)) ≤ Y := by
    by_contra no
    rw [UV.compress,ite_eq_right no] at e
    exact out (e ▸ hy)
  have no := disjoint_singleton_left.mp move.1
  have yes := singleton_subset_iff.mp move.2
  rw [slide yes no] at e
  have h := congrArg (fun S : Finset (Fin n) => S.erase i) e
  rw [erase_insert (fun e => no (mem_of_mem_erase e)),erase_insert ix] at h
  rwa [← h,insert_erase yes]

theorem orientation (hw : 2*t < W.card) (iw : i ∉ W)
    (all : ∀ X ⊆ W, X.card = t → insert i X ∈ 𝓒 {i} {j} F)
    (conflict : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = t → Y.card = t →
      Disjoint X Y → insert i X ∈ F → insert j Y ∈ F → False)
    (sa : a ⊆ W) (ca : a.card = t) (ha : insert i a ∉ F)
    (sx : X ⊆ W) (cx : X.card = t) : insert i X ∉ F := by
  intro hx
  apply ha
  refine kneser hw (P := fun Y => insert i Y ∈ F) ?_ sx sa cx ca hx
  intro U V su sv cu cv d hu
  by_contra out
  exact conflict U V su sv cu cv d hu (previous (fun m => iw (sv m)) (all V sv cv) out)

theorem disjoint_pair (ne : i ≠ j) (iw : i ∉ W) (jw : j ∉ W)
    {Y : Finset (Fin n)} (sx : X ⊆ W) (sy : Y ⊆ W) (d : Disjoint X Y) :
    Disjoint (insert i X) (insert j Y) :=
  disjoint_insert_left.mpr ⟨fun h => (mem_insert.mp h).elim ne (fun e => iw (sy e)),
    disjoint_insert_right.mpr ⟨fun e => jw (sx e),d⟩⟩

end Erdos1020.Rigidity
end FileShiftOrientation

/- Erdos1020General/ReverseStar.lean -/
section FileReverseStar
/-! Reverse a shift of a full star. The spare point needed for connectivity
may come from the number of rows or the unused ground set. -/

namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r : ℕ} {F : Family n} {a : Finset (Fin n)} {i j : Fin n}

theorem reverse_star (hk : 2 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) (room : 2*(r-1) < n-k)
    (u : ∀ X ∈ F, X.card = r) (free : ¬ F.HasHypergraphMatching k)
    (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a) (out : insert i (a.erase j) ∉ F)
    (g : IsStar k r (𝓒 {i} {j} F)) : IsStar k r F := by
  refine Covered.full ?_ u (g.card.ge.trans (UV.card_compression _ _ _).le)
  obtain ⟨C,c,all⟩ := g
  obtain ⟨gone,now⟩ := was_moved ha hj hi out
  have off : Disjoint a C := by_contra fun h => gone ((all _).mpr ⟨u _ ha,h⟩)
  have ic : i ∈ C := by
    by_contra no
    exact ((all _).mp now).2
      (disjoint_insert_left.mpr ⟨no,off.mono_left (erase_subset _ _)⟩)
  have jc := disjoint_left.mp off hj
  let S := C.erase i
  have cs : S.card = k-2 := by unfold S; rw [card_erase_of_mem ic,c]; omega
  have js : j ∉ S := fun h => jc (mem_of_mem_erase h)
  let W := (insert j C)ᶜ
  have cw : 2*(r-1) < W.card := by
    unfold W
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem jc,c]
    omega
  have iw : i ∉ W := fun m => mem_compl.mp m (mem_insert_of_mem ic)
  have jw : j ∉ W := fun m => mem_compl.mp m (mem_insert_self _ _)
  have sa : a.erase j ⊆ W := subset_compl_iff_disjoint_left.mpr
    (disjoint_insert_left.mpr ⟨notMem_erase _ _,off.symm.mono_right (erase_subset _ _)⟩)
  have each (X : Finset (Fin n)) (sx : X ⊆ W) (cx : X.card = r-1) :
      insert i X ∈ 𝓒 {i} {j} F := by
    apply (all _).mpr
    exact ⟨by rw [card_insert_of_notMem (fun m => iw (sx m)),cx]; omega,
      fun h => disjoint_left.mp h (mem_insert_self _ _) ic⟩
  have conflict : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = r-1 → Y.card = r-1 →
      Disjoint X Y → insert i X ∈ F → insert j Y ∈ F → False := by
    intro X Y sx sy _ _ d mx my
    have ne : i ≠ j := fun e => hi (e ▸ hj)
    have dis := disjoint_pair ne iw jw sx sy d
    let U := (insert i X ∪ insert j Y)ᶜ
    have dx := (disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp sx)).2
    have dy := (disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp sy)).2
    have su : S ⊆ U := subset_compl_iff_disjoint_left.mpr (disjoint_union_left.mpr
      ⟨disjoint_insert_left.mpr ⟨notMem_erase _ _,dx.symm.mono_right (erase_subset _ _)⟩,
       disjoint_insert_left.mpr ⟨js,dy.symm.mono_right (erase_subset _ _)⟩⟩)
    have cap : S.card*r ≤ U.card := by
      unfold U
      rw [cs,Nat.sub_mul,card_compl,Fintype.card_fin,card_union_of_disjoint dis,u _ mx,u _ my]
      omega
    apply free
    rw [show k = S.card+1+1 by omega]
    apply matching_insert mx ⟨i,mem_insert_self _ _⟩
    apply matching_insert (mem_filter.mpr ⟨my,dis.symm⟩) ⟨j,mem_insert_self _ _⟩
    apply pack hr su cap
    intro z sz cz hit
    obtain ⟨p,q⟩ := disjoint_union_left.mp (subset_compl_iff_disjoint_left.mp sz)
    have m := (all z).mpr ⟨cz,fun h => hit (h.mono_right (erase_subset _ _))⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨retained m (disjoint_left.mp p (mem_insert_self _ _)),
      p.symm⟩,q.symm⟩
  refine ⟨insert j S,by rw [card_insert_of_notMem js,cs]; omega,?_⟩
  intro b hb miss
  obtain ⟨jb,ds⟩ := disjoint_insert_right.mp miss
  have ib : i ∈ b := by
    by_contra no
    have hit := ((all b).mp (unchanged (i := i) hb jb)).2
    exact hit (by simpa [S,insert_erase ic] using
      (disjoint_insert_right.mpr ⟨no,ds⟩ : Disjoint b (insert i S)))
  have sb : b.erase i ⊆ W := by
    apply subset_compl_iff_disjoint_left.mpr
    refine disjoint_insert_left.mpr ⟨fun h => jb (mem_of_mem_erase h),?_⟩
    apply disjoint_left.mpr
    intro x hx he
    exact disjoint_left.mp ds (mem_of_mem_erase he) (mem_erase.mpr ⟨(mem_erase.mp he).1,hx⟩)
  exact orientation cw iw each conflict sa (by rw [card_erase_of_mem hj,u _ ha]) out
    sb (by rw [card_erase_of_mem ib,u _ hb]) (by rwa [insert_erase ib])

end Erdos1020.Rigidity
end FileReverseStar

/- Erdos1020General/ReverseClique.lean -/
section FileReverseClique
/-! Colour the tails on the clique minus one vertex. Any two disjoint
tails with opposite orientations leave exactly enough points for the
remaining rows. This works also at the tie between the two bounds. -/

namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r q : ℕ} {F : Family n} {a : Finset (Fin n)} {i j : Fin n}

theorem Clique.card (h : Clique q r F) : F.card = q.choose r := by
  obtain ⟨S,sz,g⟩ := h
  have eq : F = S.powersetCard r := by ext a; rw [g,mem_powersetCard]
  rw [eq,card_powersetCard,sz]

theorem reverse_clique (hk : 3 ≤ k) (hr : 1 ≤ r)
    (u : ∀ X ∈ F, X.card = r) (free : ¬ F.HasHypergraphMatching k)
    (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a) (out : insert i (a.erase j) ∉ F)
    (g : Clique (k*r-1) r (𝓒 {i} {j} F)) : Clique (k*r-1) r F := by
  have total : F.card = (k*r-1).choose r := by rw [← UV.card_compression {i} {j} F,g.card]
  obtain ⟨C,c,all⟩ := g
  obtain ⟨gone,now⟩ := was_moved ha hj hi out
  obtain ⟨ic,ac⟩ := insert_subset_iff.mp ((all _).mp now).1
  have jc : j ∉ C := fun h => gone ((all _).mpr ⟨by
    simpa [insert_erase hj] using insert_subset h ac,u _ ha⟩)
  let W := C.erase i
  have iw : i ∉ W := notMem_erase _ _
  have jw : j ∉ W := fun m => jc (mem_of_mem_erase m)
  have cw : W.card = k*r-2 := by unfold W; rw [card_erase_of_mem ic,c]; omega
  have bound : 3*r ≤ k*r := Nat.mul_le_mul_right _ hk
  have room : 2*(r-1) < W.card := by omega
  have sa : a.erase j ⊆ W :=
    fun _ m => mem_erase.mpr ⟨fun h => hi (h ▸ mem_of_mem_erase m),ac m⟩
  have each (X : Finset (Fin n)) (sx : X ⊆ W) (cx : X.card = r-1) :
      insert i X ∈ 𝓒 {i} {j} F :=
    (all _).mpr ⟨insert_subset ic (sx.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem (fun m => iw (sx m)),cx]; omega⟩
  have conflict : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → X.card = r-1 → Y.card = r-1 →
      Disjoint X Y → insert i X ∈ F → insert j Y ∈ F → False := by
    intro X Y sx sy cx cy d mx my
    have ne : i ≠ j := fun e => hi (e ▸ hj)
    have dis := disjoint_pair ne iw jw sx sy d
    let U := W \ (X ∪ Y)
    have cap : U.card = (k-2)*r := by
      unfold U
      rw [card_sdiff_of_subset (union_subset sx sy),card_union_of_disjoint d,cx,cy,cw,Nat.sub_mul]
      omega
    obtain ⟨S,su,cs⟩ := exists_subset_card_eq
      (show k-2 ≤ U.card by rw [cap]; simpa using Nat.mul_le_mul_left (k-2) hr)
    apply free
    rw [show k = S.card+1+1 by omega]
    apply matching_insert mx ⟨i,mem_insert_self _ _⟩
    apply matching_insert (mem_filter.mpr ⟨my,dis.symm⟩) ⟨j,mem_insert_self _ _⟩
    apply pack hr su (by rw [cs,cap])
    intro z sz cz _
    obtain ⟨zw,off⟩ := subset_sdiff.mp sz
    obtain ⟨dx,dy⟩ := disjoint_union_right.mp off
    have iz : i ∉ z := fun h => iw (zw h)
    have jz : j ∉ z := fun h => jw (zw h)
    have m := (all z).mpr ⟨zw.trans (erase_subset _ _),cz⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨retained m iz,disjoint_insert_right.mpr ⟨iz,dx⟩⟩,
      disjoint_insert_right.mpr ⟨jz,dy⟩⟩
  have count : (insert j W).card = k*r-1 := by rw [card_insert_of_notMem jw,cw]; omega
  have sub : F ⊆ (insert j W).powersetCard r := by
    intro b hb
    refine mem_powersetCard.mpr ⟨?_,u _ hb⟩
    by_cases h : j ∈ b
    · by_cases ib : i ∈ b
      · have m : b ∈ 𝓒 {i} {j} F := UV.mem_compression.mpr (.inl
          ⟨hb,by rwa [UV.compress,ite_eq_right (fun p => disjoint_singleton_left.mp p.1 ib)]⟩)
        exact (jc (((all b).mp m).1 h)).elim
      have m := UV.compress_mem_compression (u := {i}) (v := {j}) hb
      rw [slide h ib] at m
      have tail := (insert_subset_iff.mp ((all _).mp m).1).2
      have sub : b.erase j ⊆ W :=
        fun _ v => mem_erase.mpr ⟨fun e => ib (e ▸ mem_of_mem_erase v),tail v⟩
      simpa [insert_erase h] using insert_subset_insert j sub
    have bc := ((all b).mp (unchanged hb h)).1
    have ib : i ∉ b := by
      intro m
      have sb : b.erase i ⊆ W := fun _ v => mem_erase.mpr
        ⟨(mem_erase.mp v).1,bc (mem_of_mem_erase v)⟩
      exact orientation room iw each conflict sa (by rw [card_erase_of_mem hj,u _ ha]) out
        sb (by rw [card_erase_of_mem m,u _ hb]) (by rwa [insert_erase m])
    exact fun x hx => mem_insert_of_mem (mem_erase.mpr ⟨fun e => ib (e ▸ hx),bc hx⟩)
  have eq := eq_of_subset_of_card_le sub (by rw [card_powersetCard,count,total])
  exact ⟨insert j W,count,fun X => by rw [eq,mem_powersetCard]⟩

end Erdos1020.Rigidity
end FileReverseClique

/- Erdos1020General/ShiftRigidity.lean -/
section FileShiftRigidity
/-! Lift a classification for shifted families to arbitrary labelled
families, also when the two candidates have equal cardinalities. -/

namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r : ℕ} {F : Family n} {i j : Fin n}

lemma unchanged_family (h : ¬ ∃ a ∈ F, j ∈ a ∧ i ∉ a ∧ insert i (a.erase j) ∉ F) :
    F = 𝓒 {i} {j} F := by
  apply eq_of_subset_of_card_le _ (UV.card_compression _ _ _).le
  intro X hx
  refine UV.mem_compression.mpr (.inl ⟨hx,?_⟩)
  by_cases test : Disjoint ({i} : Finset (Fin n)) X ∧ ({j} : Finset (Fin n)) ≤ X
  · have xi := disjoint_singleton_left.mp test.1
    have xj := singleton_subset_iff.mp test.2
    rw [slide xj xi]
    exact by_contra (fun no => h ⟨X,hx,xj,xi,no⟩)
  rwa [UV.compress,ite_eq_right test]

theorem reverse (hk : 3 ≤ k) (hr : 2 ≤ r) (pop : k*r ≤ n) : Reverse n k r := by
  intro F u free i j _ g
  by_cases eff : ∃ a ∈ F, j ∈ a ∧ i ∉ a ∧ insert i (a.erase j) ∉ F
  · obtain ⟨a,ha,hj,hi,out⟩ := eff
    rcases g with clique | full
    · exact .inl (reverse_clique hk (by omega) u free ha hj hi out clique)
    have room : 2*(r-1) < n-k := by
      have h := Nat.mul_le_mul_right (r-1) hk
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at h
      omega
    exact .inr (reverse_star (by omega) (by omega) pop room u free ha hj hi out full)
  rwa [unchanged_family eff]

theorem from_shifted (back : Reverse n k r)
    (test : ∀ F : Family n, IsLeftShifted F → (∀ X ∈ F, X.card = r) →
      ¬ F.HasHypergraphMatching k → F.card = emcBound n r k → Model k r F) :
    Statement n k r := by
  intro F u free eq
  by_contra bad
  let P (G : Family n) := (∀ X ∈ G, X.card = r) ∧ ¬ G.HasHypergraphMatching k ∧ ¬ Model k r G
  have stable : ∀ W, P W → ∀ i j : Fin n, i < j → ∀ a ∈ W, j ∈ a → i ∉ a →
      insert i (a.erase j) ∉ W → P (𝓒 {i} {j} W) := by
    rintro W ⟨v,safe,fail⟩ i j lt _ _ _ _ _
    have sized : (W : Set (Finset (Fin n))).Sized r := fun _ h => v _ h
    exact ⟨fun _ h => sized.uvCompression (by simp) h,compress_free i j safe,
      fun g => fail (back W v safe i j lt g)⟩
  obtain ⟨G,sz,v,safe,sh,_,_,fail⟩ := shift_free_with P stable F u free ⟨u,free,bad⟩
  exact fail (test G sh v safe (sz.trans eq))

end Erdos1020.Rigidity
end FileShiftRigidity
