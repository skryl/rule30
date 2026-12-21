import Rule30.BobbinLogicReturnCyclerTwinStreamTimer

/-! During an ordinary dormant lap one pair of connectors gives the
live bank a different local history. Complement the current data,
then apply the selected substitution. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def lead : Tape := [3,4,2,2,2,2,1,2,2,2,2,1,1,1,2,1,0,0,3,2,2,2,0,0,1,2,1,1,2,2,0,3,0,0,3,3]
def trail : Tape := [3,1,0,1,2,1,1,1,4,3,1,0,0,3,3,3,4,3,1,1,0,0,0,3,1,3,0,3,1,1,1,0,1,1,1,1,0,3,1,1,1,4,3,3,0,0,0,0,1,2,2,0,0,3,0,0,0,3,3]
def finalLine : Tape := [3,4,3,4,0,3,3,1,3,4,4,3,4,0,0,4,0,0,0,3,3,1,2,0,3,3,1,1,0,3,3,0,1,2,2,0,0,3,0,0,0,3,3]

def front := cover 68 lead
def back := cover 68 trail
def finalWord := cover 67 finalLine

def lane (b : Bool) := zeros 68 ++ path b
def rotated (s : Tape) := s.tail ++ [0]
def update (v : Word) (b : Bool) := run (invert v) [b]

theorem openLane (b : Bool) : Sends (quiet b) front (lane b) [] := by
  apply (covered _ _).thenRun
  apply Reel.sound
  cases b <;> decide +kernel

theorem closeLane (b : Bool) : Sends (lane b) back (quiet b) [] := by
  apply (covered _ _).thenRun
  apply Reel.sound
  cases b <;> decide +kernel

theorem rotateLane (b : Bool) :
    Sends (rotated (lane b)) finalWord (rotated (quiet b)) [] := by
  have i : Sends (path b++[0]) finalLine (idle b++[0]) [] := by
    apply Reel.sound
    cases b <;> decide +kernel
  have j := (covered 67 _).thenRun i
  rw [←List.append_assoc,←List.append_assoc] at j
  exact j

theorem bankLane (b : Bool) (v : Word) :
    Sends (lane b) (bank v) (lane b) (bank (update v b)) := by
  have x := swap b (invert v)
  rw [twice] at x
  exact (keep v (s:=zeros 64) (Or.inl rfl)).thenRun x

theorem act (b : Bool) (v : Word) :
    Sends (quiet b) (front++bank v++back) (quiet b) (bank (update v b)) := by
  have i := ((openLane b).join (bankLane b v)).join (closeLane b)
  rw [List.nil_append,List.append_nil] at i
  exact i

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
