import Rule30.DrumEastLampRide
import Rule30.DrumEastLampFlip
import Rule30.DrumPitchLogicOrbit

/-! Decode the two pending eastern values into a single programmable
packet. The ordinary and single-lamp diagnostic paths share every
command. Neither input is needed to choose a command. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.East
open DrumMirror.Rail (Bounds check)
open Rule30.DrumEast
open Recurrent (frame frame_add)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

/-- At turn 316, depart from the rotating Lamp route. Thirteen commands
bring both distinctions to the west edge. Three plain turns and one
Logic block align the four states with the four Socket inputs. -/
def ending : List Nat := [378890,58697,42227,327344,390094,55335,240318,
  201233,116663,291401,490292,360976,389732] ++ Roll.plain 3 ++ cmd 15

def path := Roll.plain 8 ++ Lamp.transport.take 256 ++ ending
/-- The extra 16 eastern cells will be used to change clock phase. -/
def terminal (u : Data) := [0x176a4e449,0x2686b2449,0x60281a449,0x8ec132449][u.val]!

def plan (a b f : Bool) : Bounds :=
  (if f then Lamp.revisedPlan a b else Lamp.actualPlan a b).take 264 ++
    (List.range 19).map fun i => (36+7*(18-i),"1111111111111")

theorem size : path.length=283 ∧ Lamp.approach.length=51 := by decide +kernel

theorem protectedEnding : ending.all safe=true := by decide +kernel

theorem protectedPath : path.all safe=true := by
  have t := Lamp.protectedTransport
  rw [← List.take_append_drop 256 Lamp.transport,List.all_append,Bool.and_eq_true] at t
  rw [path,List.all_append,List.all_append,Roll.safePlain,t.1,protectedEnding]
  rfl

theorem decode : ∀a b f,
    check 36 (terminal (mk (xor a f) b)) path (plan a b f) 680 (Lamp.sent a b f)=true := by
  decide +kernel

def endRow (x : Row) (f : Bool) := frame (Lamp.exit (frame x 51) f) 283

theorem ordinary (x : Row) : endRow x false=frame x 335 := by
  rw [endRow,Lamp.ordinary,←frame_add,←frame_add]

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.East
