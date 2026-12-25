module

public import EMCProof.Jet.Sign
public import Vendor.Erdos1020General.Group36PencilActual

@[expose] public section

/-!
The reciprocal is proposed by iterating y(2−xy). The only test used in its
proof is the residual at the final proposal. The iteration can be replaced
without touching the soundness theorem.
-/
namespace EMCProof.Jet
open Erdos1020.Slice.Traces.Pencil.Calc

def cancel (d : Degree) (a : Box) : Box :=
  let r := select d a.pos a.neg
  ⟨a.pos-r,a.neg-r,0,0⟩
def step (d : Degree) (a y : Box) :=
  let r := cancel d ((Box.exact S 2).add (mul d a y).flip)
  cancel d (mul d y r)
def guess (d : Degree) (a : Box) :=
  let i := a.pos%B-a.neg%B
  let z : Box := ⟨S*S/i,0,0,0⟩
  let f := cancel d a
  if f.pos < B && f.neg < B then z else
    let w := step d f
    w (w (w (w (w z))))
def inv (d : Degree) (a : Box) :=
  let u := guess d a
  accept d a (load d d u.pos u.neg)
def ratio (d : Degree) (a b : Box) := mul d a (inv d b)

@[instance_reducible] def arithmetic (d : Degree) : Arithmetic Box where
  number := Box.exact S
  plus := Box.add
  minus a b := a.add b.flip
  times := mul d
  ratio := ratio d
  opposite := Box.flip
  square x := mul d x x

variable {t : At} {a b : Box} {x y : ℝ}
theorem encloses.inv (e : Suitable t.d) (u : encloses t a x) :
    encloses t (Jet.inv t.d a) x⁻¹ :=
  accept_ok e u (load_ok e _ _ _)
theorem encloses.ratio (e : Suitable t.d) (u : encloses t a x) (v : encloses t b y) :
    encloses t (Jet.ratio t.d a b) (x/y) := by
  rw [div_eq_mul_inv]
  exact encloses.mul e u (encloses.inv e v)

theorem sound (e : Suitable t.d) : @Sound Box (arithmetic t.d) (encloses t) := by
  let := arithmetic t.d
  constructor
  · intro i; rw [realNumber_eq]; exact encloses.const t i
  · intro a b x y u v; exact u.plus v
  · intro a b x y u v; rw [sub_eq_add_neg]; exact u.plus v.flip
  · intro a b x y u v; exact encloses.mul e u v
  · intro a b x y u v; exact encloses.ratio e u v
  · intro a x u; exact u.flip
  · intro a x u; rw [sq]; exact encloses.mul e u u
end EMCProof.Jet
