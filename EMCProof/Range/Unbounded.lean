module

public import EMCProof.Range.Horizontal
public import EMCProof.Range.Vertical
public import EMCProof.Range.Corner
public import EMCProof.Jet.Family

@[expose] public section

open Erdos1020.Domains
namespace EMCProof.Jet.Cover
set_option maxRecDepth 64000
set_option maxHeartbeats 100000000

theorem sides : Horizontal ∧ Vertical ∧ Complete Band.all Band.all :=
  ⟨allX,allY,Corner⟩

end EMCProof.Jet.Cover
