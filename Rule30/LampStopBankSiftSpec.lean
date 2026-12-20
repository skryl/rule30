import Rule30.GridRevisitPhaseWheelEditAlarm

/-!
The final middle plate of each Twin token receives the outgoing
parity and the token's selection bit. For an empty high register
the two cases are indices 2 and 3. Their conjunction appears in
one raw cell. On selected tokens a flip of precisely that cell
complements the outgoing parity.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Sift
open HiddenFollow.Phase (clear)

def index (b : Bool) : Fin 4 := if b then 2 else 3
def part (h : Bool) := if h then Part.carry else Part.second
def elapsed (b : Bool) := 767+Lane.c.offset (index (!b))
def edited (b : Bool) (q : Nat) := HiddenTile.Cascade.change q 1091 (!b)

def before (h b : Bool) (n q c : Nat) :=
  let i := index b
  let s := Lane.b.state i
  let a := part h
  TagRelay.Sixteen.Ending.check n q (118-Lane.b.offset i)
    (1194+s.width) (seed a i (plate a)) 0xffffffffffffffff c &&
  decide (1091<n ∧ q.testBit 1091=(h && b))

def after (b : Bool) (n q c : Nat) :=
  let p := edited b q
  let s := Lane.c.state (index (!b))
  clear (elapsed b) 135 p &&
    TagRelay.Sixteen.Ending.check s.width s.code (elapsed b) n p 0xffffffffffffffff c

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Sift
