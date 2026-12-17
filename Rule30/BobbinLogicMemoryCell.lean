import Rule30.BobbinLogicMemoryHold

/-! A pair of packets carries a digit to the chosen branch while
leaving the opposite branch empty. The second branch acts on the
entire same packet translated by one. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 500000

def pair (w a b : Tape) :=
  Sends [1,2,3,3] w [1,2,3,3] a ∧ Sends [2,2,3,4] (Suffix.rotate 1 w) [2,2,3,4] b

def left (r : Digit) : Tape := match r.val with
  | 0 => [2,2,2,2,1,1,1,1,0,0,0,0,1,2,1,1,1,1,2,1,2,2,2,2,1,1,4,1,2,2,1,1,1,1,0,1,2,2,0,0,0,0,1,1,1,0,0,0,0,1,1,0,1,2]
  | 1 => [2,2,2,2,1,1,1,0,0,0,1,2,2,2,2,3,2,2,2,2,3,2,0,3,3,2,2,2,0,0,0,0,3,2,0,2,2,0,1,1,1,2,1,1,1]
  | 2 => [2,2,2,2,1,1,1,1,2,1,2,3,0,0,0,2,2,2,0,0,0,2,2,0,2,3,0,0,0,0,1,1,1,3,2,3,4,3,1,2,0,2,1,1,1]
  | 3 => [2,2,2,2,1,1,1,1,0,0,0,0,1,1,1,1,2,1,1,1,1,0,1,2,2,2,1,1,1,1,0,0,0,1,1,1,1,4,1,2,1,0,1,2]
  | _ => [2,2,2,2,1,1,1,1,0,0,0,0,1,2,2,2,2,0,2,1,1,1,2,1,1,2,2,1,0,0,0,0,1,1,1,1,2,2,2,1,1,1,2,2,2,2,1,0,1,2]

def right (r : Digit) : Tape := match r.val with
  | 0 => [1,1,2,2,2,2,1,1,0,0,0,1,1,1,0,0,0,1,2,2,2,2,3,2,2,2,2,3,0,0,4,0,3,2,3,3,1,1,1,1,2,0,1,1,1,2,1,1,1]
  | 1 => [2,2,2,2,1,1,1,0,0,0,1,2,2,1,2,2,2,2,1,1,1,2,2,1,0,2,2,0,1,1,1,2,1,1,1]
  | 2 => [1,1,2,2,2,2,1,1,0,0,0,1,1,1,0,0,0,1,1,0,2,2,2,1,2,1,0,0,1,2,2,1,1,0,1,2,2,2,2,1,1,2,1,1,1]
  | 3 => [1,1,2,2,2,2,1,1,0,0,0,1,1,1,0,0,0,1,2,2,2,2,3,2,2,2,2,3,0,0,0,0,3,2,2,1,2,2,2,2,3,0,2,3,0,1,2,1,1,1]
  | _ => [2,2,2,2,1,1,1,1,0,0,0,0,1,1,1,1,2,1,1,2,2,1,0,0,0,0,1,1,1,1,2,2,2,1,1,1,2,2,2,2,1,0,1,2,1,0,1,1,1,1]

theorem left_ok (r : Digit) : pair (left r) [r] [] := by
  unfold pair Sends
  decide +revert +kernel

theorem right_ok (r : Digit) : pair (right r) [] [r] := by
  unfold pair Sends
  decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
