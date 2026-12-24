import Rule30.QueueDialMarksAlarm
import Rule30.DoubleRelayBobbinUniversal

/-! Use one fixed 719-label interpreter, compiled input in the
finite patch and blank exteriors. Its external controller uses
only comparisons and copies of gaps. Its two long-lived markers
store the two unbounded counters. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
open Pulse (Word)
open Ruler (frame)
local notation "ray" => Kite.depth
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000


def input (p : Two.CM.Table) (s : Two.CM.State) :=
  DoubleRelay.Bobbin.Universal.number (Two.CM.program p) (Two.CM.start p s)

def prepare (p : Two.CM.Table) (s : Two.CM.State) :=
  List.replicate (input p s) true

def alarm (x : Row) :=
  halts DoubleRelay.Bobbin.Universal.program DoubleRelay.Bobbin.Universal.entry x

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) (j : Int) :
    alarm (field (input p s) j) ↔ Two.CM.Terminates p s := by
  rw [alarm,equivalent,input,DoubleRelay.Bobbin.Universal.fixed,Two.CM.correct,Two.CM.partialRun]

theorem literalInput (p : Two.CM.Table) (s : Two.CM.State) (j : Int) :
    alarm (Anchor.move (code.row (prepare p s)) j) ↔ Two.CM.Terminates p s := by
  rw [encoded,prepare,List.length_replicate]
  exact fixed p s j

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Marks
