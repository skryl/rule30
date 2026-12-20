import Rule30.GridRevisitPhasePins

/-!
Two adjacent cells inside the next hold command. After any
incoming state, all four settings of the two cells are valid
and determine the outgoing state, including its arrival phase.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Pair
open HiddenFollow.Phase
open HiddenTile.Cascade (change)
open TagRelay.Sixteen

def width := 890
def time (d : Bool) := 655-Tap.delay d
def gate (x y : Bool) := !x || y
def target (x y : Bool) : State := if y then .base else if x then .high else .low
def duration (x y : Bool) := 603+(target x y).phase
def patch (q : Nat) (x y : Bool) := change (change q 830 x) 831 y

def before (d : Bool) (q cert : Nat) :=
  let s := Tap.out d
  let m := span true+s.width
  Ending.check width q (time d) m (HiddenFollow.Phase.seed s true) 0xffffffffffffffff cert &&
  decide (q.testBit 830=true ∧ q.testBit 831=d)

def after (x y : Bool) (q cert : Nat) :=
  let s := target x y
  let a := patch q x y
  clear (duration x y) 1199 a &&
  Ending.check s.width s.code (duration x y) width a 0xffffffffffffffff cert

end Rule30.Grid.Revisit.PhaseCounter.Pair
