import Rule30.PentaMirrorStation

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}
open Toll (plate)
open Toll.Station (Driver machine)
open Rule30.HiddenTile.Holly.Home (period)
variable {Q : Type} (u : Driver Q)

def board (p : Two.CM.Table) (σ : Two.CM.State) (t : Nat) :=
  (joint (machine p σ) t).1

theorem agrees (p : Two.CM.Table) (σ : Two.CM.State) :
    board p σ=(machine p σ).film := by
  funext t
  rw [board,coupling]

/-- The register uses ordinary Rule 30 except for an OR at one
fixed site. The unbounded eastward medium is auxiliary. -/
theorem universal (p : Two.CM.Table) (σ : Two.CM.State) :
    (∃t,plate.fires (board p σ t)) ↔ Two.CM.Terminates p σ := by
  rw [agrees,Toll.Station.universal]

theorem recurring (p : Two.CM.Table) (σ : Two.CM.State) :
    (∀n,∃t,n≤t ∧ Toll.sparse (board p σ) t) ↔ Two.CM.Terminates p σ := by
  rw [agrees,Toll.Station.recurrent]


end Rule30.Penta.Mirror
