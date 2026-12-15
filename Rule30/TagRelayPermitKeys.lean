import Rule30.HiddenTileHollyHubClock

/-! A single lead program for all pending tails. The receiver reads the
appended word only after a physical copy of the head has been exposed.
All eight addresses are legal. An append that would overflow the three
slots is declined. The tag interpretation below requires no overflow. -/
namespace Rule30.TagRelay.Permit
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Queue (tape input)

def head (i : Value) := !i.val.testBit 2

def write (a i : Value) (v : Bool) : Value :=
  let w := (tape i).tail
  input (if v && decide ((w ++ tape a).length ≤ 3) then w ++ tape a else w)

def next (a i : Value) := write a i (head i)
def short (a : Value) := decide (a=0)

def enter (i : Value) : Phase := [3,4,0,5,6,7,2,1][i.val]!

def leave (s : Bool) (i : Value) (v : Bool) : Phase :=
  (if s then [8,2,1,7,2,5,3,6] else [0,1,4,4,3,7,6,6])[2*(i.val%4)+v.toNat]!

def lead := List.replicate 135 (0 : Key) ++
  Hub.keys "000000001002000100200010020001002000220001002000000"

def program (a : Value) : String := [
  "01001000000222001000001000",
  "2211200212100",
  "00011010021001200100",
  "2100200012020220200100",
  "12201000220000212100",
  "21012000021000100",
  "0220001000201002100",
  "000110200000000110021000"][a.val]!

def pad (a : Value) : Nat := [504,513,504,504,504,513,513,504][a.val]!
def follow (a : Value) : Code := List.replicate (pad a) 0 ++ Hub.keys (program a)

set_option maxRecDepth 6000
set_option maxHeartbeats 40000000

theorem leadCost : cost lead=220 := by decide +kernel
theorem followCost (a : Value) : cost (follow a)=552 := by decide +revert +kernel

theorem enter_eq (i : Value) : Holly.apply lead (entry (arrive (label i)))=enter i := by
  decide +revert +kernel

private theorem still (a : Value) (u : Phase) :
    Holly.apply (List.replicate (pad a) 0) u = u := by
  have h : ∀ u : Phase,Holly.apply (List.replicate 9 0) u=u := by decide +kernel
  have b (n : Nat) : Holly.apply (List.replicate (9*n) 0) u = u := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,←List.replicate_append_replicate,Holly.apply.add,ih,h]
  have e : ∀ j : Value,pad j=9*(pad j/9) := by decide +kernel
  rw [e a]
  exact b _

theorem leave_eq (a i : Value) (v : Bool) :
    Holly.apply (follow a) (leave (short a) i v)=entry (write a i v) := by
  rw [follow,Holly.apply.add,still]
  decide +revert +kernel

end Rule30.TagRelay.Permit
