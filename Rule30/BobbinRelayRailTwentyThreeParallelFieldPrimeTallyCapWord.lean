import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeTallyCapBoard
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCappedLayout

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The weighted threshold is true exactly when the fixed fifteen-cell detector
fires. Failure freezes the first cell high. No observer needs to count
pulses or to know the value of the deadline.
-/

namespace Field.Pair.Prime.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Rule30.Two.Barrington (Cycle rank)

variable {α : Type} {x y s : Tape} {n i k t r l m w j : Nat}

namespace Quota
open Rotor
open Rotor.Cap (drive detector)
open Rule30.Selector.Weighted.Receiver.Live (bell)

variable {a : α → Bool} {u : Program α}

def stop (u : Program α) (m : Nat) := Capped.stop (epochs u m)
def board (a : α → Bool) (u : Program α) (m : Nat) :=
  Capped.board (seed a u m) (wall u m) (cap u m) (epochs u m)

theorem armed (a : α → Bool) (u : Program α) (m : Nat) :
    Capped.Ready (seed a u m) (wall u m) (index a u m) (cap u m) :=
  ⟨by unfold wall;omega,(ready a u m).1,(ready a u m).2,included a u m⟩

theorem fires (h : m≤total a u) :
    clock a u m≤stop u m ∧ detector.fires (Rule30.run (board a u m) (clock a u m)) ∧
    ∀s<clock a u m, ¬detector.fires (Rule30.run (board a u m) s) :=
  Capped.fires (armed a u m) ((early a u m).mpr h)

theorem frozen (h : total a u<m) (l : stop u m≤t) :
    Rule30.run (board a u m) t 0=true :=
  Capped.frozen (armed a u m) (by have g := early a u m;omega) l

theorem silent (h : total a u<m) (t : Nat) :
    ¬detector.fires (Rule30.run (board a u m) t) :=
  Capped.silent (armed a u m) (e:=epochs u m) (by have g := early a u m;omega) t

theorem alarm (a : α → Bool) (u : Program α) (m : Nat) :
    (∃ t,detector.fires (Rule30.run (board a u m) t)) ↔ m≤total a u :=
  (Capped.alarm (armed a u m) (epochs u m)).trans (early a u m)

theorem western (a : α → Bool) (u : Program α) (m : Nat) :
    HiddenTile.Restart.Past (board a u m) (-4*↑(stop u m)) :=
  Capped.west _ _ _ _

theorem east (a : α → Bool) (u : Program α) (m : Nat) (p : Int)
    (h : 10984+↑(anchor u m)<p) : board a u m p=false :=
  Capped.east _ _ _ _ _ h

end Quota

end Field.Pair.Prime.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
