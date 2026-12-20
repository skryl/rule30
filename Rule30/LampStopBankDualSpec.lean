import Rule30.GridRevisitPhaseWheelEditAlarm

/-!
In the seventh subslot of a factored token, the middle plate
sends a retained bit precisely for a selected marker with low
incoming parity. The two indices are distinguished by the old
high register. Clearing the bit exchanges their landings.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Survive
open HiddenFollow.Phase (clear)

def index (b : Bool) : Fin 4 := if b then 1 else 0
def part (h : Bool) := if h then Part.second else Part.carry
def elapsed (b : Bool) := 808+Lane.c.offset (index b)
def edited (q : Nat) := HiddenTile.Cascade.change q 1107 false

def before (h : Bool) (i : Fin 4) (n q c : Nat) :=
  let s := Lane.b.state i
  let a := part h
  TagRelay.Sixteen.Ending.check n q (77-Lane.b.offset i)
    (1194+s.width) (seed a i (plate a)) 0xffffffffffffffff c &&
  decide (1107<n ∧ q.testBit 1107=(h && !i.val.testBit 1))

def after (b : Bool) (n q c : Nat) :=
  let p := edited q
  let s := Lane.c.state (index b)
  clear (elapsed b) 94 p &&
    TagRelay.Sixteen.Ending.check s.width s.code (elapsed b) n p 0xffffffffffffffff c

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Survive
