import Rule30.PentaMirrorUniform

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}
open Toll (plate sparse)
open Toll.Station (machine cable lifted uniform initialMask)
open Rule30.HiddenTile.Holly.Home (period)
variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem row : showRow p σ 0=uniform := by
  rw [showRow,evolve,init]

theorem fixed :
    (∀t,sparse (showRow p σ) t ↔ plate.fires (showRow p σ t)) ∧
    ((∃t,plate.fires (showRow p σ t)) ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (showRow p σ) t) ↔ Two.CM.Terminates p σ) :=
  Toll.Station.coupled p σ (showRow p σ) (row p σ) (rule p σ)

theorem changed (t : Nat) (i : Int) :
    showRow p σ (t+1) i≠step (showRow p σ t) i ↔
      i= -1 ∧ (evolve p σ (t+1)).2.west 0=true := by
  rw [returnAt]
  exact Toll.Station.changed p σ _ (row p σ) (rule p σ) _ _


end Rule30.Penta.Mirror
