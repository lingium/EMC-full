module

public import Vendor.Erdos1020General.Group04ChordWeights

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/ChordShare.lean -/
section FileChordShare
/-! The lower coefficient is at least the fraction of all rows meeting
a given label. It suffices to union bound the two star probabilities. -/

open Finset
noncomputable section
namespace Erdos1020.Slice

variable {n k r s : ℕ}

def PointShare (k r : ℕ) := (1:ℝ) / k ≤ lowWeight k r

theorem union_count (hs : s ≤ n) (hr : 1 ≤ r) :
    Twin.star n s r ≤ s * (n-1).choose (r-1) := by
  induction s with
  | zero => simp [Twin.star]
  | succ s ih =>
    have u := ih (by omega)
    have h : (n-s).choose r =
        (n-(s+1)).choose (r-1) + (n-(s+1)).choose r := by
      simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hr,
        show n-(s+1)+1 = n-s by omega] using Nat.choose_succ_succ (n-(s+1)) (r-1)
    have le := Nat.choose_le_choose (r-1) (show n-(s+1) ≤ n-1 by omega)
    unfold Twin.star at u ⊢
    rw [Nat.succ_mul]
    omega

theorem union_prob (hs : s ≤ n) (hr : 1 ≤ r) (hn : r ≤ n) :
    (n:ℝ) * ((Twin.star n s r : ℝ) / n.choose r) ≤ (s:ℝ)*r := by
  have pos : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hn
  rw [← mul_div_assoc,div_le_iff₀ pos]
  have count : n * (n-1).choose (r-1) = n.choose r * r := by
    simpa only [Nat.sub_add_cancel hr,Nat.sub_add_cancel (hr.trans hn)] using
      Nat.add_one_mul_choose_eq (n-1) (r-1)
  have he : n * Twin.star n s r ≤ s*r*n.choose r := calc
    _ ≤ n * (s * (n-1).choose (r-1)) := Nat.mul_le_mul_left n (union_count hs hr)
    _ = s * (n * (n-1).choose (r-1)) := by ac_rfl
    _ = _ := by rw [count]; ac_rfl
  exact_mod_cast he

theorem point_share (hk : 2 ≤ k) (hr : 2 ≤ r) : PointShare k r := by
  let q := k*r-1
  have nr : r ≤ q := (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have ns : k-1 ≤ q := by
    have := Nat.mul_le_mul_left k (by omega : 1 ≤ r)
    rw [Nat.mul_one] at this
    unfold q
    omega
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have pos : (0:ℝ) < q.choose r := by exact_mod_cast Nat.choose_pos nr
  have star : (Twin.star q (k-1) r : ℝ) / q.choose r = 1 - failure k r := by
    unfold failure
    rw [Twin.star,Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _)),sub_div,div_self pos.ne']
  have u := union_prob ns (by omega : 1 ≤ r) nr
  have v := union_prob ns (by omega : 1 ≤ r-1) (show r-1 ≤ q by omega)
  rw [star,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at u
  change (q:ℝ) * target k r ≤ _ at v
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at v
  have eq : (q:ℝ) = (k:ℝ)*r - 1 := by
    unfold q
    rw [Nat.cast_sub (by nlinarith : 1 ≤ k*r),Nat.cast_mul,Nat.cast_one]
  have h : (r:ℝ)-1 ≤ (q:ℝ)*failure k r := by linarith only [eq,u]
  have p := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega) : (1:ℝ) ≤ k))
  rw [PointShare, lowWeight, div_le_div_iff₀ kp
    (add_pos_of_nonneg_of_pos (target_nonneg k r) (failure_pos hk hr))]
  apply (mul_le_mul_iff_right₀ qp).mp
  linarith only [p,v]

end Erdos1020.Slice
end
end FileChordShare

/- Erdos1020General/ChordBoundary.lean -/
section FileChordBoundary
/-! The boundary matrices. The one-sided measure has a sign after
symmetrizing in the two labels, before performing any average over rows. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {ι : Type*} [Fintype ι] {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
  {c : Fin n → ℝ} {U : Row n → ℝ} {X : Row n} {i j : Fin n}

abbrev Kernel (n : ℕ) := Row n → Fin n → Fin n → ℝ
def Sym (q : Kernel n) : Prop := ∀ X i j, q X i j = q X j i

def flux (H : Row n → ℝ) (c : Fin n → ℝ) (X : Row n) (i j : Fin n) :=
  H (X.erase i) * (c j - c i)

def boundary (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ)
    (q : Kernel n) (F : ι → Kernel n) (a b : ι) :=
  avg (space r (Fin n)) fun X =>
    (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j * q X i j * (F a X i j * F b X i j)) / r

def Boundary (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) (F : ι → Kernel n) :=
  ∀ q, Sym q → (∀ X i j, 0 ≤ q X i j) → (∀ a, Sym (F a)) → Positive (boundary r H c U q F)

theorem Decreasing.erase (h : Decreasing H) (hi : i ∈ X) (hj : j ∈ X) (le : i ≤ j) :
    H (X.erase i) ≤ H (X.erase j) := by
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  have x := h (X.erase i) i j lt (mem_erase.mpr ⟨lt.ne.symm,hj⟩) (notMem_erase i X)
  rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨lt.ne,hi⟩)] at x
  exact x

theorem flux_add (h : Decreasing H) (hc : Antitone c) (hi : i ∈ X) (hj : j ∈ X) :
    0 ≤ flux H c X i j + flux H c X j i := by
  unfold flux
  rcases le_total i j with le | le
  · linarith only [mul_nonneg (sub_nonneg.mpr (h.erase hi hj le)) (sub_nonneg.mpr (hc le))]
  linarith only [mul_nonneg (sub_nonneg.mpr (h.erase hj hi le)) (sub_nonneg.mpr (hc le))]

theorem Pair.with_field (h : Pair k r G H) (hc : Antitone c)
    (hu : ∀ X ∈ G, 0 ≤ U X) (hi : i ∈ X) (hj : j ∈ X) :
    0 ≤ U X * ((flux H c X i j + flux H c X j i)/2) := by
  by_cases hx : X ∈ G
  · exact mul_nonneg (hu X hx) (div_nonneg (flux_add h.dec hc hi hj) (by norm_num))
  simp [flux,h.off hx hi,h.off hx hj]

theorem symmetrize (X : Row n) (w : Fin n → Fin n → ℝ) :
    (∑ i ∈ X, ∑ j ∈ X, w i j) = ∑ i ∈ X, ∑ j ∈ X, (w i j + w j i) / 2 := by
  simp only [← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun i j => w j i)]
  ring

theorem Pair.boundary (h : Pair k r G H) (hc : Antitone c)
    (hu : ∀ X ∈ G, 0 ≤ U X) (F : ι → Kernel n) : Boundary r H c U F := by
  intro q hq nz sym
  unfold Slice.boundary
  refine Positive.avg (space r (Fin n)) (fun X a b =>
    (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j * q X i j * (F a X i j * F b X i j)) / r) ?_
  intro X _
  let M := fun (i j : Fin n) (a b : ι) =>
    (U X * ((flux H c X i j + flux H c X j i)/2) * q X i j) *
      (F a X i j * F b X i j)
  have he (a b : ι) :
      (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j * q X i j * (F a X i j * F b X i j)) / r =
        (r:ℝ)⁻¹ * ∑ i ∈ X, ∑ j ∈ X, M i j a b := by
    rw [div_eq_inv_mul, symmetrize X (fun i j =>
      U X * flux H c X i j * q X i j * (F a X i j * F b X i j))]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold M
    rw [hq X j i, sym a X j i, sym b X j i]
    ring
  simp_rw [he]
  refine Positive.smul (Positive.sum X (fun i a b => ∑ j ∈ X, M i j a b) ?_) (by positivity)
  intro i hi
  refine Positive.sum X (M i) (fun j hj => ?_)
  exact (Positive.outer (fun a => F a X i j)).smul
    (mul_nonneg (h.with_field hc hu hi hj) (nz X i j))

theorem Pair.priced_boundary (h : Pair k r G H) (hr : 2 ≤ r) (hn : r < n)
    {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hu : ∀ X ∈ G, 0 ≤ U X) (F : ι → Kernel n) :
    Boundary r H (price r G H a b t) U F :=
  h.boundary (h.ordered hr hn ha hb ht) hu F


end Erdos1020.Slice
end
end FileChordBoundary

/- Erdos1020General/ChordUpper.lean -/
section FileChordUpper
/-! The two nonnegative localizing factors on a selected upper row.
The hypotheses use k+1 rows, the invocation of LS uses k. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {X : Row n}

def rate (n r : ℕ) := (r:ℝ) / (n-r:ℕ)
def slack (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (upWeight k r - K r univ (upperTest k r G H) X) / (rate n r * lowWeight (k+1) r)

def label (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  price r G H (upWeight k r) (lowWeight k r) (lowWeight (k+1) r)

def Localizes (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ∀ X ∈ G, 0 ≤ slack k r G H X ∧
    K r univ (nested (r-1) H) X ≤ target k r ∧
    rate n r * lowWeight (k+1) r * slack k r G H X ≤ upWeight k r

theorem off_size (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    n-r = k*r-1 ∧ r < n ∧ 2*r ≤ n := by
  have cap := (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  rw [Nat.succ_mul] at pop
  omega

theorem rate_pos (hr : 2 ≤ r) (hn : r < n) : 0 < rate n r :=
  div_pos (by exact_mod_cast (show 0 < r by omega)) (by exact_mod_cast Nat.sub_pos_of_lt hn)

theorem Pair.off_upper (h : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (hx : X ∈ G) :
    K r univ (upperTest k r G H) X ≤ upWeight k r ∧
    K r univ (nested (r-1) H) X ≤ target k r := by
  have eq : Xᶜ.card = k*r-1 := by
    rw [card_compl,Fintype.card_fin,h.uniform _ hx,(off_size hk hr pop).1]
  have size : r ≤ Xᶜ.card := by rw [eq]; exact (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have sup : K (r-1) univ H X ≤ K (r-1) univ (ind (Positives H)) X :=
    avg_mono fun Y _ => h.dom Y
  rw [K_count h.pos_uniform,eq] at sup
  rw [K_test size, K_count h.uniform, eq, K_nested (S := univ) (X := X) size]
  constructor
  · have u := comparison hk hr _ _
      (row_bound hk (by omega) pop ls h.shifted h.uniform h.pos_sub hx)
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left sup (low_pos hk hr).le) _) u
  exact sup.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast row_lower hk hr pop ls h.shifted h.uniform h.pos_sub hx)
    (Nat.cast_nonneg _))

theorem Pair.localizes (h : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) : Localizes k r G H := by
  intro X hx
  obtain ⟨le,t⟩ := h.off_upper hk hr pop ls hx
  have pos := mul_pos (rate_pos hr (off_size hk hr pop).2.1) (low_pos (by omega : 2 ≤ k+1) hr)
  refine ⟨div_nonneg (sub_nonneg.mpr le) pos.le,t,?_⟩
  rw [slack, mul_div_cancel₀ _ pos.ne']
  refine sub_le_self _ (div_nonneg (sum_nonneg fun Z _ => ?_) (Nat.cast_nonneg _))
  apply add_nonneg
  · apply mul_nonneg (up_nonneg hk hr)
    unfold ind
    split <;> norm_num
  apply mul_nonneg (low_pos hk hr).le
  exact div_nonneg (sum_nonneg fun Y _ => (h.range Y).1) (Nat.cast_nonneg _)

theorem Pair.boundary_test {ι : Type*} [Fintype ι] (h : Pair (k+1) r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (F : ι → Kernel n) :
    Boundary r H (label k r G H) (slack k r G H) F ∧
    Boundary r H (label k r G H) (fun _ => 1) F := by
  have e {U : Row n → ℝ} := h.priced_boundary (ι := ι) (U := U) hr (off_size hk hr pop).2.1 (up_nonneg hk hr)
    (low_pos hk hr).le (low_pos (by omega : 2 ≤ k+1) hr).le
  exact ⟨e (U := slack k r G H) (fun X hx => (h.localizes hk hr pop ls X hx).1) F,
    e (U := fun _ => 1) (fun _ _ => zero_le_one) F⟩

end Erdos1020.Slice
end
end FileChordUpper
