import Rule30.PentaTollEastDuetPeriod
import Rule30.ForwardLoomB75StrikeWait

namespace Rule30.Penta.Toll.East.StrikePort
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

/-! Change the first two Holly commands to turn the freshly
returned site 5 into a real pulse on the Strike input at −8.
The five spins, launch time, sensor and later commands are unchanged. -/

abbrev Digit := Fin 4
abbrev Register := Two.Feedback.Five.State
def state (i : Digit) : Register := ⟨i.val,by omega⟩
def code (i : Digit) := Two.Feedback.Five.packet (state i)
def high (i : Digit) := i.val.testBit 0
def lead : List Nat := [89832,13682,327684,327684,327684,327684,327684]

set_option maxRecDepth 6000 in
theorem guards : Holly.guard 89832=true ∧ Holly.guard 13682=true := by
  constructor <;> decide +kernel

end Rule30.Penta.Toll.East.StrikePort
