import Rule30.BobbinLogicTailTriple
import Rule30.BobbinLogicTailPush
import Rule30.BobbinLogicReturnCallsAges

/-! Two short raw controls leading into and out of the three-way switch.
Their residual letters vanish before the stretchable part of the path. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Direct
open Drift (Sends)
abbrev Mode := Triple.Mode
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def endHead : Tape := [3,2,2,2,3,2,4,1,1,3,2,3,0,1,2,1,2,0] ++ idle 55

def top : Mode → Tape
  | some b => Ages.A' b
  | none => endHead

def low : Mode → Tape
  | some b => Ages.X' b
  | none => endHead

def finish : Mode → Tape
  | some _ => Ages.suffix
  | none => idle 8

def input (m : Mode) (q : Nat) := top m ++ idle q ++ finish m
def output (m : Mode) (q : Nat) := low m ++ idle q ++ finish m
def exit (m : Mode) (q : Nat) := (top m).tail ++ idle q ++ finish m ++ [3]
def launch : Tape := [3,3,3,0,0,3,3,3,0,3,0,3,3,3,0,0,3,0,3,3,3,0,3,3,3,3,0,3,0,3,0,0,3,3,0,0,0,3,3,0,3,3,3,0,3,0,0,3,3,3]
def land : Tape := [3,3,3,3,0,3,0,3,3,0,3,3,3,3,0,3,3,0,3,0,3,3,0,3,0,3,3,0,3,0,3,3,3,3,0,3,3,3,0,3,3,0,3,3,0,3,3,3,0,3,3,3,0,3,3,3,3,0,3,3,0,3,3,3,3,0,3]

def prev : Mode → Tape
  | some false => [4,3,1,1,1,4,1]
  | some true => [4,4,1,4,1,2,2]
  | none => [4,0,2,4,4,1,3]

def post : Mode → Tape
  | some false => [0,0,2,2,4,1,4]
  | some true => [0,1,1,0,1,2,4]
  | none => [4,0,2,1,2,4,1]

def early : Mode → Tape
  | some false => [1,4,1,0,4,1,1,1,0,1,1,1,0,4,4,4,4,3,3,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | some true => [4,4,4,4,4,4,4,4,4,1,0,3,1,0,4,4,4,4,4,4,4,4,1,4,1,2,4,4,4,4,4,4,4,4,4,4,4,1,1,4,4,4,4,1,4,4,4,4,3,3,2,4,4,4,4,4,4,3,3,4]
  | none => [3,1,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

def late : Mode → Tape
  | some false => [4,4,4,4,1,2,2,2,1,4,2,4,4,4,4,4,3,2,2,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | some true => [4,4,4,4,4,4,4,4,1,1,0,2,0,1,2,3,4,4,4,4,4,1,4,0,0,4,4,4,4,4,4,4,4,4,4,4,1,3,4,4,4,4,1,1,4,4,4,3,3,4,4,4,4,4,4,4,3,3,3]
  | none => [2,1,2,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

theorem opened (m : Mode) :
    Sends (low m) launch (Triple.first m ++ prev m ++ early m) [] := by
  apply Reel.sound
  cases m with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

theorem final (m : Mode) :
    Sends (Triple.first m ++ post m ++ late m) land (top m).tail [] := by
  apply Reel.sound
  cases m with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Direct
