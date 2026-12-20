import Rule30.BobbinLogicReturnWingsClock

/-! The two halves exchange the roles of the controllers every three
sweeps. One half writes three new cells. The other returns the same
number of cells in the opposite alphabet. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

def up : Tape := [1,2,2]
def down : Tape := [4,2,0]

def left (m : Nat) := A ++ Reel.ticks 1 m ++ B
def right (n : Nat) := C ++ Reel.ticks 2 n ++ D

theorem push (m : Nat) : Sends up (left m) down (right (m+3)) := by
  have e : Sends up A [4,0,1] C := by apply Reel.sound;decide +kernel
  have f : Sends [4,0,1] [1] [4,0,1] [2] := by apply Reel.sound;decide +kernel
  have g : Sends [4,0,1] B down (Reel.ticks 2 3 ++ D) := by
    apply Reel.sound;decide +kernel
  simpa only [left,right,Reel.ticks_add,List.append_assoc] using
    (e.join (Reel.copies f m)).join g

theorem pass (n : Nat) : Sends down (right n) up (left n) := by
  have e : Sends down C [4,1,4] A := by apply Reel.sound;decide +kernel
  have f : Sends [4,1,4] [2] [4,1,4] [1] := by apply Reel.sound;decide +kernel
  have g : Sends [4,1,4] D up B := by apply Reel.sound;decide +kernel
  exact (e.join (Reel.copies f n)).join g

theorem exchange (m n : Nat) :
    Sends up (left m ++ right n) up (right (m+3) ++ left n) :=
  (push m).join (pass n)

theorem returnStep (m n : Nat) :
    Sends down (right (m+3) ++ left n) down (left (m+3) ++ right (n+3)) :=
  (pass (m+3)).join (push n)

theorem fresh (m n : Nat) : registers m n=left m ++ right n := by
  simp only [registers,left,right,List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings
