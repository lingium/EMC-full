module

@[expose] public section

namespace EMCProof.Jet

/-- A bit at the start of each of n consecutive blocks of size s. -/
def starts (s n : Nat) := ((1 <<< (s * n)) - 1) / ((1 <<< s) - 1)

/-- Widen each of n slots from s to t bits in every block selected by mask.
First move pairs of slots together, then move the second member of each pair. -/
def widen : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, v => v
  | fuel + 1, s, t, n, mask, v =>
    if n ≤ 1 then v else
      let pairs := (n + 1) / 2
      let z := widen fuel (2*s) (2*t) pairs mask v
      let even := z &&& (((1 <<< s) - 1) * starts (2*t) pairs * mask)
      even ||| ((z ^^^ even) <<< (t - s))

/-- Restore the 192-bit coefficient slots only during reduction. Each input digit
has the sign in its low bit. The negative magnitudes occupy a separate block. -/
def expandRow (pitch span nx ny count width v : Nat) : Nat :=
  let columns := starts (2*span) count
  let rows := columns * starts (192*pitch) ny
  let a := widen 5 (nx*ny*width) (2*span) count 1 v
  let b := widen 12 (nx*width) (192*pitch) ny columns a
  let c := widen 12 width 192 nx rows b
  let signs := c &&& (rows * starts 192 nx)
  let magnitudes := (c ^^^ signs) >>> 1
  let negative := magnitudes &&& ((signs <<< width) - signs)
  (magnitudes ^^^ negative) ||| (negative <<< span)

end EMCProof.Jet
