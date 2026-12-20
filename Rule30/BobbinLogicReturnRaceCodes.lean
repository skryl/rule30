import Rule30.BobbinLogicReturnTransferStep

/-! Five-sweep timer codes. At phase four each code yields one
chosen letter. A competing timer can instead erase every letter
without changing its own history. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race
open Drift (Sends Wait flat)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

def leftSignal : Tape := [3,1,2,4,0]

def left : Digit → Tape
  | ⟨0,_⟩ => [3,3,1,1,1,2,2,2,2,1,1,1,1,0,0,0,0,2,1,2,2,2,2,1,1,1,1,0,0,2,1,1,1,2,2,2,0,0,0,0,2,1,1,1,2,1,1,3,3,3]
  | ⟨1,_⟩ => [3,3,1,1,1,2,2,2,2,1,1,2,2,2,2,0,2,1,1,0,0,0,0,2,1,2,2,2,2,1,1,1,1,0,0,2,1,1,1,2,2,2,0,0,0,2,1,1,1,2,1,1,3,3,3]
  | ⟨2,_⟩ => [3,3,1,1,1,2,2,2,2,1,1,2,2,2,2,0,0,2,1,1,0,0,0,0,2,1,2,2,2,2,1,1,1,1,0,0,2,1,1,1,2,2,2,0,0,2,1,1,1,2,1,1,3,3,3]
  | ⟨3,_⟩ => [3,3,1,1,1,2,2,2,2,1,1,2,2,2,2,0,0,0,2,1,1,0,0,0,0,2,1,2,2,2,2,1,1,1,1,0,0,2,1,1,1,2,2,2,0,2,1,1,1,2,1,1,3,3,3]
  | _ => [3,3,1,1,1,2,2,2,2,1,1,2,2,2,2,0,0,0,0,2,1,1,0,0,0,0,2,1,2,2,2,2,1,1,1,1,0,0,2,1,1,1,2,2,2,2,1,1,1,2,1,1,3,3,3]

theorem leftHold (i : Digit) : Wait 5 (left i) [i] := by
  apply Reel.sound
  decide +revert +kernel

theorem leftErase (i : Digit) : Sends leftSignal (left i) leftSignal [] := by
  apply Reel.sound
  decide +revert +kernel

def rightSignal : Tape := [3,1,4,3,0]

def right : Digit → Tape
  | ⟨0,_⟩ => [3,3,1,1,1,2,2,2,1,1,1,1,2,2,2,0,0,0,0,2,1,1,1,0,2,1,2,2,2,2,0,0,0,1,2,1,2,2,2,2,0,2,1,1,1,2,2,2,2,1,2,2,2,2,0,2,2,1,2,2,1,1,3,3,3]
  | ⟨1,_⟩ => [3,3,1,1,1,2,2,2,1,1,1,1,2,2,2,0,0,0,0,2,1,2,2,2,2,0,2,1,1,2,1,2,2,2,2,0,0,0,0,1,2,2,2,2,0,2,2,1,2,2,1,1,3,3,3]
  | ⟨2,_⟩ => [3,3,1,1,1,2,2,2,1,1,1,1,2,2,2,0,0,0,0,2,2,1,2,2,2,2,0,2,1,1,1,2,2,2,2,1,1,1,1,0,2,1,2,2,2,2,0,0,0,1,2,2,2,2,0,2,2,1,2,2,1,1,3,3,3]
  | ⟨3,_⟩ => [3,3,1,1,1,2,2,2,1,1,1,1,2,2,2,0,0,0,0,2,1,2,2,2,2,0,2,2,1,1,1,1,2,2,0,0,0,0,2,1,1,1,1,2,2,1,2,2,2,0,2,2,1,2,2,1,1,3,3,3]
  | _ => [3,3,1,1,1,2,2,2,1,1,1,1,2,2,2,0,0,0,0,2,1,1,1,0,0,0,0,2,3,1,2,1,1,2,2,0,2,2,2,1,1,0,0,0,0,2,2,0,0,0,0,3,3,1,3,4,3,1,1,2,2,2,2,1,2,2,2,2,0,2,2,1,2,2,1,1,3,3,3]

theorem rightHold (i : Digit) : Wait 5 (right i) [i] := by
  apply Reel.sound
  decide +revert +kernel

theorem rightErase (i : Digit) : Sends rightSignal (right i) rightSignal [] := by
  apply Reel.sound
  decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race
