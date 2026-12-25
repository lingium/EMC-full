module

public import EMCProof.Merged

@[expose] public section

open Erdos1020 Erdos1020.Domains Erdos1020.Slice.Traces.Moments
namespace EMCProof.Point

inductive Vec (α : Type) where
  | const (v : α)
  | fork (l r : Vec α)

def Vec.get {α : Type} : Vec α → ℕ → α
  | .const v, _ => v
  | .fork l r, i => if i % 2 == 0 then l.get (i/2) else r.get (i/2)

def zones : List Region := [.low,.middle,.far,.small,.medium,.large]
end EMCProof.Point
