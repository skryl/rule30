import Rule30.GridRevisitPhaseWheelEditAlarm

/-!
A second, independent one-cell intervention for Wheel. If the
low register is empty we can switch the high register alone.
The raw high cell is one site to the right at age 64.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Alternate
open HiddenFollow.Phase (clear)

def start (b : Bool) : Fin 4 := if b then 1 else 3
def port (b : Bool) := Part.first.send (start (!b))
def elapsed (b : Bool) := 815+Lane.b.offset (port b)
def edited (b : Bool) (q : Nat) := HiddenTile.Cascade.change q 1131 (!b)

def before (b : Bool) (n q c : Nat) :=
  let i := start b
  let s := Lane.a.state i
  TagRelay.Sixteen.Ending.check n q (64-Lane.a.offset i)
    (1194+s.width) (seed .first i (plate .first)) 0xffffffffffffffff c &&
  decide (1131<n ∧ q.testBit 1131=b)

def after (b : Bool) (n q c : Nat) :=
  let p := edited b q
  let s := Lane.b.state (port b)
  clear (elapsed b) 107 p &&
    TagRelay.Sixteen.Ending.check s.width s.code (elapsed b) n p 0xffffffffffffffff c

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Alternate
