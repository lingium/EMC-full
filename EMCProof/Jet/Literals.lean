module

public import EMCProof.Jet.Packing
public import EMCProof.Jet.Witness
public meta import EMCProof.Jet.Witness

public meta section

namespace EMCProof.Jet
open Lean Elab Term

/-- Unpadded Base64 keeps the integer witnesses in the Lean source. -/
def coefficients (text : String) : Except String ByteArray := do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8
  let mut lookup := Array.replicate 256 64
  for i in [:64] do
    lookup := lookup.set! alphabet[i]!.toNat i
  let mut bytes := ByteArray.empty
  let mut acc := 0
  let mut bits := 0
  for ch in text.toUTF8 do
    if ch == 10 || ch == 13 then continue
    let v := lookup[ch.toNat]!
    if v == 64 then throw "invalid Base64 digit"
    acc := 64 * acc + v
    bits := bits + 6
    if bits ≥ 8 then
      bits := bits - 8
      bytes := bytes.push (acc >>> bits).toUInt8
      acc := acc % (1 <<< bits)
  if bits == 6 || acc != 0 then throw "invalid Base64 tail"
  return bytes

/-- Signed variable-length integers. Packing happens before proof checking. -/
def parseNat (a : ByteArray) (pos : ℕ) : Option (ℕ × ℕ) := Id.run do
  let mut n := 0
  for j in [:21] do
    if h : pos+j < a.size then
      let b := a[pos+j].toNat
      n := n ||| ((b % 128) <<< (7*j))
      if b < 128 then return some (n,pos+j+1)
    else return none
  return none

def grab (a : ByteArray) : StateT Nat (Except String) Nat := do
  let some (v,n) := parseNat a (← get) | throw "invalid signed coefficient"
  set n
  return v

/-- Bound the length of decimal numerals in a Lean proof export. -/
def literal (x : Nat) : Expr := Id.run do
  let chunks := x.log2 / 2048
  let mut e := mkRawNatLit (x >>> (2048 * chunks))
  for i in [:chunks] do
    let low := (x >>> (2048 * (chunks - i - 1))) % (1 <<< 2048)
    e := mkApp2 (mkConst ``Nat.add) (mkRawNatLit low)
      (mkApp2 (mkConst ``Nat.shiftLeft) e (mkRawNatLit 2048))
  return e

def readRow (a : ByteArray) (d l : Degree) (nx ny count : Nat) :
    StateT Nat (Except String) Expr := do
  if nx > l.x+1 || ny > l.y+1 || count > 20 then throw "row larger than shape"
  let mut values := Array.replicate (nx*ny*count) 0
  let mut largest := 0
  for k in [:count] do
    for i in [:nx] do
      for j in [:ny] do
        let x ← grab a
        let digit := 2*((x+1)/2) + x%2
        largest := max largest digit
        values := values.set! (i + nx*(j + ny*k)) digit
  if largest == 0 then return mkRawNatLit 0
  if largest ≥ 2^139 then throw "scalar larger than input mask"
  let width := largest.log2 + 1
  let packed := values.foldr (fun digit acc => digit ||| (acc <<< width)) 0
  return mkApp7 (mkConst ``expandRow) (mkRawNatLit d.pitch) (mkRawNatLit (stride d l))
    (mkRawNatLit nx) (mkRawNatLit ny) (mkRawNatLit count) (mkRawNatLit width) (literal packed)

def unpack (a : ByteArray) (d : Degree) : StateT Nat (Except String) (Array Expr) := do
  let dx ← grab a
  let dy ← grab a
  let n ← grab a
  let m ← grab a
  if d.x != dx || d.y != dy || d.len > 4096 then throw "wrong polynomial degrees"
  let mut items := Array.replicate 1085 (mkRawNatLit 0)
  for i in [:6] do
    let x ← readRow a d d (dx+1) (dy+1) 1
    items := items.set! (2*i+1) x
  let mut start := 13
  let mode ← grab a
  if mode > 1 then throw "unknown matrix layout"
  let dims := List.replicate 10 1 ++ Erdos1020.Slice.Traces.Moments.common ++
    (if mode == 1 then List.replicate 218 1 ++ Erdos1020.Slice.Traces.Moments.more else [])
  for height in dims do
    let rank ← grab a
    if rank > height then throw "invalid number of columns"
    for i in [:height] do
      let x ← readRow a d d.half n m rank
      items := items.set! (start+i) x
    start := start+height
  if (← get) != a.size then throw "excess data"
  return items

elab "polynomials% " dx:num dy:num text:str : term => do
  let .ok bytes := coefficients text.getString | throwError "invalid polynomial encoding"
  let d := Degree.mk dx.getNat dy.getNat
  match (unpack bytes d).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (a,_) =>
    let ty := Lean.mkConst ``Nat
    return mkApp2 (Lean.mkConst ``Point.Vec.get) ty (Fast.balanced ty (mkRawNatLit 0) a 11)
end EMCProof.Jet
