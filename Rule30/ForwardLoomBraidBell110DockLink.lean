import Rule30.ForwardLoomBraidBell110Pin
import Rule30.HiddenTileHollySupply

/-! Two short command blocks carry the four Bell110 states
through the eight-state Holly port in either direction. -/

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

open Routing (Op)

def outward : Op := ⟨18,28,105007999,14⟩
def inward : Op := ⟨12,17,85066,9⟩

def enter : Phase → Value
  | .low => 5
  | .rise => 7
  | .middle => 4
  | .high => 3

def decode (i : Value) : Phase :=
  if i=5 then .low else if i=7 then .rise else if i=4 then .middle else .high

def exitPort : Phase → Value
  | .low => 3
  | .rise => 6
  | .middle => 7
  | .high => 2

def lift (f : Phase → Phase) : Holly.Map := fun i => exitPort (f (decode i))

theorem lifted (s : Phase) (f : Phase → Phase) : lift f (enter s)=exitPort (f s) := by
  cases s <;> rfl

set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

theorem safeOut : outward.Safe := by
  exact ⟨by decide,by decide,by decide +kernel⟩

theorem safeIn : inward.Safe := by
  exact ⟨by decide,by decide,by decide +kernel⟩

theorem outTable (s : Phase) : ∀e : Fin 2048,
    Relay.test outward 8 (width (entry (enter s))) (stored s.data)
      (data (entry (enter s))) e.val=true := by
  cases s <;> decide +kernel

theorem inTable (s : Phase) : ∀e : Fin 64,
    Relay.test inward (width (entry (exitPort s))) 8 (data (entry (exitPort s)))
      (stored s.data) e.val=true := by
  cases s <;> decide +kernel

end Rule30.ForwardLoom.Braid.Bell110Dock
