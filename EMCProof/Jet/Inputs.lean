module

public import EMCProof.Jet.Evaluate

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Parameters
open Erdos1020.Slice.Traces.Moments Erdos1020.Slice.Traces.Moments.Code
namespace EMCProof.Jet
open EMCProof.Normal

def primary (d : Degree) (p : Prices) : Atom → Box
  | .x => p.high.x
  | .y => p.high.y
  | .b => p.high.b
  | .B => p.high.B
  | .bt => p.low.b
  | .Bt => p.low.B
  | .gap => p.gap d
  | .diff => Box.exact 0 0
def blankArg (_ : Scalar) := Box.exact S 0
def inputs (d : Degree) (p : Prices) : Atom → Box
  | .diff => eval d (primary d p) blankArg difference
  | i => primary d p i
def params (d : Degree) (p : Prices) (a : Wire.Area) (z : Region) (i : Scalar) :=
  eval d (inputs d p) blankArg (normalized a z i)

noncomputable def constantArgs (e : Env) := {e with arg := fun _ => 0}
noncomputable def common (e : Env) : Env :=
  {e with atom := fun i => if i = .diff then 0 else e.atom i
          arg := fun _ => 0
          hx := e.hx
          hy := e.hy}

variable {m r : ℕ} {t : At} {p : Prices} (fit : Suitable t.d) (h : Prices.Ok t p m r)
    (hm : 2 ≤ m) (hr : 3 ≤ r)
include fit h hm hr

theorem first_stage (z : Region) :
    InputOk t (primary t.d p) blankArg (common (env m r z hm hr)) := by
  refine ⟨fit,?_,?_⟩
  · intro i
    cases i with
    | x => exact h.1.x
    | y => exact h.1.y
    | b => exact h.1.b
    | B => exact h.1.B
    | bt => exact h.2.b
    | Bt => exact h.2.B
    | gap => exact h.gap fit hm hr
    | diff => simpa [encloses,primary,Box.exact,common] using Has.literal t t.d 0
  · intro _
    simpa [blankArg,common] using encloses.const t 0

theorem second_stage (z : Region) :
    InputOk t (inputs t.d p) blankArg (constantArgs (env m r z hm hr)) := by
  have j := first_stage fit h hm hr z
  refine ⟨fit,?_,j.arg⟩
  intro i
  cases i <;> first | exact j.atom .x | exact j.atom .y | exact j.atom .b | exact j.atom .B |
    exact j.atom .bt | exact j.atom .Bt | exact j.atom .gap | exact j.correct difference

omit fit h in
theorem constant_read (z : Region) (i : Scalar) :
    (constantArgs (env m r z hm hr)).read (normalized (Wire.area m r) z i) =
    (env m r z hm hr).arg i := by
  let e := constantArgs (env m r z hm hr)
  let a := primitive (Symbolic.argument (Wire.area m r) z i)
  have d : orderX i ≤ a.x ∧ orderY i ≤ a.y := of_decide_eq_true (allowed _ _ i)
  have core_ok : ∀ j, Part.val e (core j) = Code.Field.atVars (Wire.source m r) j := by
    intro j
    cases j <;> simp [e,constantArgs,core,EMCProof.Normal.Part.plain,Part.val,Env.read,env,Code.value,
      source,Symbolic.target,exactInputs,reciprocal,Code.Field.atVars,Wire.source]
  have u := primitive_ok e (Wire.source m r) core_ok (Symbolic.argument (Wire.area m r) z i)
  rw [Symbolic.argument_eq] at u
  have j : Part.val e ⟨orderX i,orderY i,normalized (Wire.area m r) z i⟩ =
      Sparse.coefficientsAt m r z i := (Part.lower_val e d.1 d.2).trans u
  exact Part.via e _ _ j

theorem priceInputs (z : Region) : InputOk t (inputs t.d p) (params t.d p (Wire.area m r) z)
    (env m r z hm hr) := by
  have j := second_stage fit h hm hr z
  refine ⟨fit,j.atom,?_⟩
  intro i
  rw [← constant_read hm hr z i]
  exact j.correct _
end EMCProof.Jet
