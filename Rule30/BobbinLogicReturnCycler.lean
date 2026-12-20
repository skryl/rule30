import Rule30.BobbinLogicReturnRebaseScale

/-! One five-high location reads the running offset of the *first*
sweep. It writes a charged base-five unit or a single ordinary high
if that offset is selected. The full history at the location's east
edge equals its input for each of the five possible offsets. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler
open Action (rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

inductive Mode where
  | charged
  | plain

def route : Mode → Tape
  | .charged => [4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,3,2,4,3,4,4,1,1,3,1,3,3,0,3,2,1,3,0,4,4,1,4]
  | .plain => [4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,3,3,4,4,4,4,1,4,3,2,3,0,0,1,2,0,1,2,1,4,2,3,4,4,4,4,3,3,1,1,4,4,4,3,3]

def result : Mode → Tape
  | .charged => Rebase.image 0
  | .plain => [2]

def steps : Mode → Nat
  | .charged => 54
  | .plain => 67

def packet (m : Mode) (i : Digit) : Tape := i :: (route m ++ [0])

theorem packet_length (m : Mode) (i : Digit) : (packet m i).length=steps m := by
  cases m <;> rfl

def sample : Tape := [0,0,0,0,0]

theorem sample_charged (i : Digit) :
    Sends (packet .charged i) sample (packet .charged i)
      (if i = 2 then result .charged else []) := by
  apply Reel.sound
  decide +revert +kernel

theorem sample_plain (i : Digit) :
    Sends (packet .plain i) sample (packet .plain i)
      (if i = 2 then result .plain else []) := by
  apply Reel.sound
  decide +revert +kernel

theorem sample_ok (m : Mode) (i : Digit) :
    Sends (packet m i) sample (packet m i) (if i = 2 then result m else []) := by
  cases m with
  | charged => exact sample_charged i
  | plain => exact sample_plain i

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler
