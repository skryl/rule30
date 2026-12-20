import Rule30.GridRevisitPhaseWheelRaw

/-!
A second adjacent read at tick 117. The left cell holds the
complement of the low bit and the right cell holds the high bit.
Complementing only the left cell swaps states 2 and 3. This is a
diagnostic change to a row, separate from the autonomous orbit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Edit
open HiddenFollow.Phase (clear)

def control : Fin 4 → Fin 4
  | 2 => 3
  | 3 => 2
  | i => i

def port (i : Fin 4) := Part.first.send (control i)
def elapsed (i : Fin 4) := 762+Lane.b.offset (port i)
def edited (i : Fin 4) (q : Nat) := HiddenTile.Cascade.change q 1074 (i.val.testBit 0)

def before (i : Fin 4) (n q c : Nat) :=
  let s := Lane.a.state i
  TagRelay.Sixteen.Ending.check n q (117-Lane.a.offset i)
    (1194+s.width) (seed .first i (plate .first)) 0xffffffffffffffff c &&
  decide (1075<n ∧ q.testBit 1074=(!i.val.testBit 0) ∧ q.testBit 1075=i.val.testBit 1)

def after (i : Fin 4) (n q c : Nat) :=
  let p := edited i q
  let s := Lane.b.state (port i)
  clear (elapsed i) 160 p &&
    TagRelay.Sixteen.Ending.check s.width s.code (elapsed i) n p 0xffffffffffffffff c

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Edit
