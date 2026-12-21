import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionLayout
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionRead

/-!
The arithmetic program and both background signals use one initial
row. Every observation theorem refers to the forward Rule 30 orbit.
The separate diagnostic reverses the control once at a chosen visit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Motion.Input
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic.Store
open Rule30.Complexity
open Positive (Plan Pin)

variable {α : Type}

def tick (u : Tally.Program α) (p : Plan α) (j : Nat) := Flag.origin u p+4008*j
def site (u : Tally.Program α) (p : Plan α) (j : Nat) : Int :=
  ↑(Flag.origin u p)-↑(Flag.wall u p)-1842*↑j
def value (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat) :=
  state (code w) (data a w) (initial a u p) j
def safe (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat) :=
  Legal (code w) (data a w) (initial a u p) j

theorem atRay (u : Tally.Program α) (p : Plan α) (j : Nat) :
    (tick u p j:Int)-↑(Flag.wall u p+5850*j:Nat)=site u p j := by
  unfold tick site
  omega

theorem run (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat)
    (l : safe a u p w j) :
    LiveAt (steps (steps (seed a u p w) 2) (tick u p j)) (Flag.wall u p+5850*j)
      (value a u p w j) (code w) (data a w) j := by
  rw [tick,steps_add]
  exact (start a u p w).run (by unfold Flag.wall;omega) l

theorem observe (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat)
    (l : safe a u p w j) :
    let v := Rule30.run (board a u p w)
    let r := value a u p w j
    let t := tick u p j
    let z := site u p j
    v (t+2499) (z-1049)=decide (r.count=0) ∧
    v (t+12*r.count+9) (z+12*↑r.count-1)=r.bit := by
  have h := run a u p w j l
  exact ⟨h.zero (by unfold Flag.wall;omega) (natural _ _) (atRay u p j),
    h.read (natural _ _) (atRay u p j)⟩

def event (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat) :=
  Flag.origin u p+travel (code w) (data a w) 0 (initial a u p).bit j

def branch (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat) :=
  control (code w) (data a w) 0 (initial a u p).bit j

def position (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat) : Int :=
  ↑(event a u p w j)-↑(Flag.wall u p+5850*j:Nat)

theorem signed (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat) :
    (event a u p w j:Int)=↑(tick u p j)+
      12*balance (code w) (data a w) 0 (initial a u p).bit j := by
  have h := timing (code w) (data a w) 0 (initial a u p).bit j
  unfold event tick
  omega

theorem visit (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat) :
    Contact (steps (steps (seed a u p w) 2) (event a u p w j))
      (Flag.wall u p+5850*j) (branch a u p w j) (code w) (data a w) j := by
  have h := (start a u p w).contact.run (by unfold Flag.wall;omega) j
  rw [Nat.zero_add] at h
  rw [event,steps_add]
  exact h

/-- This physical marker theorem does not require a lower bound on the
signed sum. The event time includes the signed travel correction. -/
theorem read (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j : Nat) :
    Rule30.run (board a u p w) (event a u p w j+9) (position a u p w j-1)=branch a u p w j :=
  (visit a u p w j).raw (natural _ _) rfl

theorem force (a : α → Bool) (u : Tally.Program α) (p : Plan α) (w : Program α) (j k : Nat) :
    let v := Rule30.run (board a u p w)
    let t := event a u p w j
    let z := position a u p w j
    let b := !v (t+9) (z-1)
    let e := changed v (t+9) (z-1) b
    let d := next (code w) (data a w) j b
    let r := travel (code w) (data a w) (j+1) d k
    let s := lag (code w) (data a w) j b
    e (t+9+s+r+9) (z+9+↑s-5850+↑r-5850*↑k-1)=control (code w) (data a w) (j+1) d k := by
  intro v t z b
  exact intervention (by unfold Flag.wall;omega) (visit a u p w j)
    (show (t:Int)-↑(Flag.wall u p+5850*j:Nat)=z by rfl) b k

end Field.Pair.Prime.SixPulse.Command.Motion.Input
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
