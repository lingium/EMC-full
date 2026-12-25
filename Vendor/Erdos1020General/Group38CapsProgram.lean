module

public import Vendor.Erdos1020General.PencilFront
public import Vendor.Erdos1020General.Group26ParamPowers

@[expose] public section

/- Sources from Rasmus Hjulskov v2.0.0 (MIT). See Vendor/README.md.
Consecutive files are grouped with separate scopes to share imports. -/

/- Erdos1020General/CapsProgram.lean -/
section FileCapsProgram
/-! Eleven strict inequalities suffice for all of the sharper moment tables. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc.Caps
open Parameters Erdos1020.Domains Moments

section code
open scoped Arithmetic
open Arithmetic
variable {α : Type} [Arithmetic α]

def code (corner : Bool) (q : Data α) :=
  let x := q.x
  let y := q.y
  let b := q.b
  let B := q.B
  let e := b*y/(1-y+b*y)
  let f := (1+x-2*x*y)/(1-x*y)
  let s := 1+x-x*y
  let C := if corner then (7:α)/6 else 4/3
  let pos := fun u v => f*(B-(B-b)*(1-v))/b - f*B*y*(1-(1-b)*(1-u))*s/b
  let neg := fun v => f*(1-B+(B-b-(1-B+B*y)*(1-b)*s)*(1-v))/b
  let en := fun u => ((1-b)*b+square (B-b))*(1-u)/(b*b)
  let star := (1+x-2*x*y)*(1-y)*square (1-B*x*y)/((1+x)*(1-x*y)*square (1-y+b*y))
  [C-pos e (e+1/10), C-neg (e+1/10),
   C-pos (e+1/10) (e+3/10), C-neg (e+3/10),
   4/3-pos (e+3/10) (61/100), 4/3-neg (61/100),
   1-17/20*star,5/4-11/10*star,
   9/5-en e,8/5-en (e+1/10),5/4-en (e+3/10)]

def check (pos : α → Bool) (corner : Bool) (p : Data α) := (code corner p).all pos

end code

section
variable {α : Type} [Arithmetic α] {R : α → ℝ → Prop} {p : Data α} {q : Data ℝ}
variable {c : Bool}

def Valid (q : Inputs) (c : Bool) := ∀ u ∈ @code ℝ reals c (form q), 0 < u

theorem extract_code (s : Sound R) (h : Related R p q) :
    (@code (Link R) (Link.via s) c h.link).map Link.code = code c p := by
  cases c <;> rfl

theorem extract_value (s : Sound R) (h : Related R p q) :
    (@code (Link R) (Link.via s) c h.link).map Link.value = @code ℝ reals c q := by
  cases c <;> rfl

theorem check_sound {q : Inputs} {pos : α → Bool} (s : Sound R)
    (test : ∀ a x, R a x → pos a = true → 0 < x)
    (h : Related R p (form q)) (ok : check pos c p = true) : Valid q c := by
  intro u hu
  rw [← extract_value s h] at hu
  rw [check,← extract_code s h] at ok
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  exact test _ _ t.yes (List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨t,ht,rfl⟩))

end

noncomputable section

def fact (q : Inputs) := (1+q.x-2*q.x*q.y)/(1-q.x*q.y)
def scale (q : Inputs) := 1+q.x-q.x*q.y
def upper (q : Inputs) (u v : ℝ) :=
  fact q*(q.B-(q.B-q.b)*(1-v))/q.b -
    fact q*q.B*q.y*(1-(1-q.b)*(1-u))*scale q/q.b
def lower (q : Inputs) (v : ℝ) :=
  fact q*(1-q.B+(q.B-q.b-(1-q.B+q.B*q.y)*(1-q.b)*scale q)*(1-v))/q.b
def maxV (q : Inputs) (u : ℝ) := ((1-q.b)*q.b+(q.B-q.b)^2)*(1-u)/(q.b*q.b)
def radius (d : Bool) : ℝ := if d then 7/6 else 4/3

theorem values (q : Inputs) (d : Bool) :
    @code ℝ reals d (form q) =
      let c := radius d
      let e := left q
      [c-upper q e (e+1/10), c-lower q (e+1/10),
       c-upper q (e+1/10) (e+3/10), c-lower q (e+3/10),
       4/3-upper q (e+3/10) (61/100),4/3-lower q (61/100),
       1-17/20*star q,5/4-11/10*star q,
       9/5-maxV q e,8/5-maxV q (e+1/10),5/4-maxV q (e+3/10)] := by
  cases d <;> rfl

end

end Erdos1020.Slice.Traces.Pencil.Calc.Caps
end FileCapsProgram

/- Erdos1020General/CapsBridge.lean -/
section FileCapsBridge
/-! Relate the reciprocal coordinates and the rational data to the real point caps. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc.Caps
open Parameters Erdos1020.Domains Moments

open EMC
variable {n m r : ℕ}

theorem recip (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    inflation n r = fact (exactInputs m r) ∧ siteScale n r = scale (exactInputs m r) := by
  have p : Wire.Space n m r := ⟨hm,hr,pop⟩
  have u : (0:ℝ) < (m:ℝ) := by positivity
  have v : (0:ℝ) < (r:ℝ) := by positivity
  have e := p.room
  have d : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast (show r < n by omega))
  rw [p.ground] at d
  simp only [p.fac_eq,p.scale_eq,Wire.Vars.fac,Wire.Vars.scale,Wire.Vars.N,Wire.source,
    fact,scale,exactInputs,reciprocal] at d ⊢
  have g : 0 < 1-1/(m:ℝ)*(1/(r:ℝ)) :=
    sub_pos.mpr ((mul_lt_of_lt_one_right (rec_pos (by omega : 1 ≤ m))
      (rec_lt (by omega : 2 ≤ r))).trans (rec_lt hm))
  constructor
  · rw [div_eq_div_iff d.ne' g.ne']
    field_simp
    ring
  rw [div_eq_iff (by linarith : ((m:ℝ)+1)*r-1-r+1 ≠ 0)]
  field_simp
  ring

theorem upper_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) (u v : ℝ) :
    posCap n m r u v = upper (exactInputs m r) u v := by
  rw [posCap,(recip hm hr pop).1,(recip hm hr pop).2,upWeight,sub_sub_cancel,upWeight]
  rfl

theorem lower_eq (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) (v : ℝ) :
    negCap n m r v = lower (exactInputs m r) v := by
  rw [negCap,siteSlope,(recip hm hr pop).1,(recip hm hr pop).2,upWeight,upWeight]
  rfl

theorem energy_eq (u : ℝ) : vCap m r u = maxV (exactInputs m r) u := rfl

noncomputable def width (c : Bool) : Region → ℝ
  | .far => 4/3
  | _ => radius c

noncomputable def limit : Region → ℝ
  | .low => 1
  | .high => 9/5
  | .middle => 8/5
  | _ => 5/4

def choice (m r : ℕ) := decide (25 ≤ m+1 ∧ 24 ≤ r)

theorem data_eq (hm : 4 ≤ m) (r : ℕ) (z : Region) :
    ((Draw.values (m+1) r z).cap:ℝ) = width (choice m r) z ∧
    ((Draw.values (m+1) r z).variance:ℝ) = limit z := by
  have t : ¬ m+1 ≤ 4 := by omega
  by_cases a : 25 ≤ m+1 ∧ 24 ≤ r <;> cases z <;>
    simp only [Draw.values,Draw.numberFor,choice,t,a,ite_false] <;>
    norm_num [Draw.profile,width,radius,limit]

end Erdos1020.Slice.Traces.Pencil.Calc.Caps
end FileCapsBridge

/- Erdos1020General/CapsRun.lean -/
section FileCapsRun
/-! Evaluate the cap tests at points and on entire reciprocal strips and squares. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc.Caps
open Parameters Erdos1020.Domains Moments

variable {m r : ℕ}

def grid (m r : ℕ) := check Frac.pos false (Frac.grid m r)

theorem grid_valid (hm : 4 ≤ m) (hr : 3 ≤ r) (ok : grid m r = true) :
    Valid (exactInputs m r) false := by
  rw [← fixed_eq (by omega) hr]
  exact check_sound Frac.sound (fun _ _ h => h.positive) (Frac.grid_exact m r) ok

def accepted (p : Data (Strip 1)) :=
  @check _ (Jet.ops Ball.span 1) (fun u => (Jet.eval Ball.span 1 u).pos) false p

theorem strip_valid {p : Data (Strip 1)} {t : ℝ} {q : Inputs}
    (ht : |t| ≤ 1) (h : Related (Jet.captures Ball.Fits t 1) p (form q))
    (ok : accepted p = true) : Valid q false := by
  let _ : Arithmetic (Strip 1) := Jet.ops Ball.span 1
  exact check_sound (Jet.closed Ball.closed (Ball.span_fits ht) 1).toSound
    (pos := fun a => (Jet.eval Ball.span 1 a).pos)
    (fun _ _ w => (Jet.exact_eval Ball.closed.toSound (Ball.span_fits ht) w).strict) h ok

def stripX (r : ℕ) :=
  accepted (@horizontal _ (Jet.ops Ball.span 1) r (interval 0 1 48))

def stripY (m : ℕ) :=
  accepted (@vertical _ (Jet.ops Ball.span 1) m (interval 0 1 48))

theorem param (hm : 24 ≤ m) :
    ∃ t, |t| ≤ 1 ∧ reciprocal m = ((1:ℕ):ℝ)/(48:ℕ)+t*(1/(48:ℕ)) := by
  obtain ⟨a,b⟩ := lt24 hm
  refine ⟨48*reciprocal m-1, by rw [abs_le]; constructor <;> linarith,?_⟩
  norm_num
  ring

theorem x_valid (hm : 24 ≤ m) (hr : 3 ≤ r) (ok : stripX r = true) :
    Valid (exactInputs m r) false := by
  obtain ⟨t,ht,eq⟩ := param hm
  rw [← lineX_eq (by omega) hr,eq]
  let _ : Arithmetic (Strip 1) := Jet.ops Ball.span 1
  exact strip_valid ht ((Jet.closed Ball.closed (Ball.span_fits ht) 1).toSound.horizontal
    (interval_exact t 0 1 48) r) ok

theorem y_valid (hm : 4 ≤ m) (hr : 24 ≤ r) (ok : stripY m = true) :
    Valid (exactInputs m r) false := by
  obtain ⟨t,ht,eq⟩ := param hr
  rw [← lineY_eq (by omega : 2 ≤ m) (by omega : 3 ≤ r),eq]
  let _ : Arithmetic (Strip 1) := Jet.ops Ball.span 1
  exact strip_valid ht ((Jet.closed Ball.closed (Ball.span_fits ht) 1).toSound.vertical
    (interval_exact t 0 1 48) m) ok

def box :=
  let _ : Arithmetic (Strip 1) := Jet.ops Ball.span 1
  let _ : Arithmetic (Rect 1 1) := Jet.ops (outerUnit 1) 1
  check (fun a => (collapse 1 1 a).pos) true (rectData 0 0 1 48 1 48)

theorem box_valid (hm : 24 ≤ m) (hr : 24 ≤ r) (ok : box = true) :
    Valid (exactInputs m r) true := by
  obtain ⟨t,ht,p⟩ := param hm
  obtain ⟨v,hv,q⟩ := param hr
  let _ : Arithmetic (Strip 1) := Jet.ops Ball.span 1
  let _ : Arithmetic (Rect 1 1) := Jet.ops (outerUnit 1) 1
  have s := Jet.closed Ball.closed (Ball.span_fits hv) 1
  have a := (Jet.closed s (Jet.exact_const Ball.closed.toSound (Ball.span_fits ht) v 1) 1).toSound
  have x := xInterval_exact hv t 0 1 1 48
  have y := interval_exact v 0 1 48
  rw [← p] at x
  rw [← q] at y
  refine check_sound a (pos := fun a => (collapse 1 1 a).pos)
    (fun _ _ w => (collapse_exact ht hv w).strict) (p := rectData 0 0 1 48 1 48) ?_ ok
  exact a.corner hm hr x (Jet.exact_const s.toSound y t 1)
    (Jet.exact_const s.toSound (s.toSound.initial y 8) t 1)
    (fun z => Jet.exact_const s.toSound (s.toSound.coefficient y z) t 1)
    (fun u hu => Jet.exact_const s.toSound
      (Jet.exact_const Ball.closed.toSound (Ball.haze_fits u hu) v 1) t 1)

end Erdos1020.Slice.Traces.Pencil.Calc.Caps
end FileCapsRun

/- Erdos1020General/CapsTable.lean -/
section FileCapsTable
/-! All 420 points, 41 strips and the simultaneous corner for the cap tests. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc.Caps
open Parameters Erdos1020.Domains Moments

variable {m r : ℕ}

def across (m : ℕ) := (List.range' 3 21).all (grid m)

set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

theorem finite (m : ℕ) (hm : 4 ≤ m) (tm : m ≤ 23) : across m = true := by
  interval_cases m <;> decide +kernel

theorem grid_checked (hm : 4 ≤ m) (hr : 3 ≤ r) (tm : m < 24) (tr : r < 24) :
    Valid (exactInputs m r) false := by
  have t := finite m hm (by omega)
  rw [across,List.all_eq_true] at t
  exact grid_valid hm hr (t r (by simp only [List.mem_range'_1]; omega))

theorem x_checked (r : ℕ) (hr : 3 ≤ r) (tr : r < 24) : stripX r = true := by
  interval_cases r <;> decide +kernel

theorem y_checked (m : ℕ) (hm : 4 ≤ m) (tm : m < 24) : stripY m = true := by
  interval_cases m <;> decide +kernel

theorem both : box = true := by decide +kernel

theorem wrong_table : check Frac.pos true (Frac.grid 4 23) = false := by decide +kernel

theorem verified (hm : 4 ≤ m) (hr : 3 ≤ r) :
    Valid (exactInputs m r) (decide (25 ≤ m+1 ∧ 24 ≤ r)) := by
  rcases Nat.lt_or_ge m 24 with h|h
  · rw [decide_eq_false (by omega : ¬ (25 ≤ m+1 ∧ 24 ≤ r))]
    rcases Nat.lt_or_ge r 24 with t|t
    · exact grid_checked hm hr h t
    exact y_valid hm t (y_checked m hm h)
  rcases Nat.lt_or_ge r 24 with t|t
  · rw [decide_eq_false (by omega : ¬ (25 ≤ m+1 ∧ 24 ≤ r))]
    exact x_valid h hr (x_checked r hr t)
  rw [decide_eq_true (by omega : 25 ≤ m+1 ∧ 24 ≤ r)]
  exact box_valid h t both

end Erdos1020.Slice.Traces.Pencil.Calc.Caps
end FileCapsTable

/- Erdos1020General/CapsClose.lean -/
section FileCapsClose
/-! Every sharpened column table is valid for its entire range. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc.Caps
open Parameters Erdos1020.Domains Moments

variable {m r : ℕ}

theorem sharpen (hm : 4 ≤ m) (hr : 3 ≤ r) (z : Region)
    (w : Valid (exactInputs m r) (choice m r)) :
    Sharpen ((m+1)*r-1) m r z (width (choice m r) z) (limit z) := by
  have hm' : 2 ≤ m := by omega
  have f := Traces.initial hm' hr rfl
  have t := star_eq f (∅ : Family ((m+1)*r-1)) (fun _ => 0)
  rw [Valid,values] at w
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    sub_pos] at w
  obtain ⟨p,q,a,b,c,d,l,s,h,i,j⟩ := w
  cases z <;> constructor <;>
    simp only [upper_eq hm' hr rfl,lower_eq hm' hr rfl,energy_eq,eLo,eHi,vHi,t,
      ← left_eq hm' hr,width,limit]
  all_goals first
    | exact p.le
    | exact q.le
    | exact a.le
    | exact b.le
    | exact c.le
    | exact d.le
    | exact Or.inl l.le
    | exact Or.inl s.le
    | exact Or.inr h.le
    | exact Or.inr i.le
    | exact Or.inr j.le

theorem checked (m : ℕ) (hr : 3 ≤ r) (z : Region) : CheckedCaps m r z := by
  intro hm
  obtain ⟨u,v⟩ := data_eq hm r z
  rw [u,v]
  exact sharpen hm hr z (verified hm hr)

theorem wire (p : Wire.Space n m r) (z : Region) (h : Wire.area m r ≠ .four) :
    (Wire.source m r).tests z (Draw.values (m+1) r z).cap
      (Draw.values (m+1) r z).variance :=
  (p.caps_iff z).mp (checked m p.hr z) h

end Erdos1020.Slice.Traces.Pencil.Calc.Caps
end FileCapsClose
