import Rule30.TrackSpoolQuotientProgram
import Rule30.GridRevisitPhaseWheelEditRead

/-!
A second output port that can be reused causally. The first plates
of s34 and s56 give a uniform, raw conjunction at age 63. A one-cell
intervention there exchanges two arrivals on the s34 plate.
-/
namespace Rule30.TrackSpool.Quotient.Tap
open LampStop.Octave (Lane Op)
open Grid.Revisit.PhaseCounter
open HiddenFollow.Phase (clear)
open Plan.Packed (join)

def gate (b : Bool) : Op := test b
def start (u : Bool) : S := if u then 0 else 1
def target (u : Bool) : S := start (!u)
def elapsed (u : Bool) := 834+Lane.g.offset (target u)
def edited (u : Bool) (q : Nat) := HiddenTile.Cascade.change q 1127 (!u)

def before (b : Bool) (i : S) (p n q c : Nat) :=
  let k := Lane.a.offset i
  let s := Lane.a.state i
  let flight := if k≤63 then
    TagRelay.Sixteen.Ending.check n q (63-k) (1194+s.width)
      (join 1 1194 (Wheel.layer .second p k) s.code) 0xffffffffffffffff c
    else decide (n=1194 ∧ q=Wheel.layer .second p 63)
  flight && decide (1127<n ∧ q.testBit 1127=(b && decide (i=0)))

def after (u : Bool) (n q c : Nat) :=
  let p := edited u q
  let s := Lane.g.state (target u)
  clear (elapsed u) 80 p &&
    TagRelay.Sixteen.Ending.check s.width s.code (elapsed u) n p 0xffffffffffffffff c

end Rule30.TrackSpool.Quotient.Tap
