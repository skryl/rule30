import Rule30.PentaTollEastStrikeGridReturn

namespace Rule30.Penta.Toll.East.StrikeGrid
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650
open HiddenTile.Holly.Home (batchSame loadSame)
open Meter (spins spinCost spinApply)
open Routing.Op (Pins)
open StrikePort (Digit Register)

/-! A fixed western prefix of 524288 cells suffices for
one whole cycle, including reconstruction of the starting packet. -/

open Two.Feedback.Control (Dense.pins)

variable {x y : Row} {n : Nat}

theorem skewPinsMany (k : Nat) (h : Pins x n y) :
    Pins (skewed k x) (111*k+n) (skewed k y) := by
  induction k with
  | zero => simpa [skewed] using h
  | succ k ih =>
    rw [skewed,skewed,show 111*(k+1)+n=37+(37+(37+(111*k+n))) by omega]
    exact skewPins (skewPins (skewPins ih))

theorem finishPins (h : Pins x n y) :
    Pins (finish x) (15289+n) (finish y) := by
  have a : Pins (Toll.entry (skewed 7 x)) (815+n) (Toll.entry (skewed 7 y)) := by
    rw [show 815+n=19*2+(111*7+n) by omega]
    exact Two.Feedback.Control.Dense.pins inGuard (skewPinsMany 7 h)
  intro j l u
  rw [finish,finish,Holly.Home.Nine.issue,Holly.Home.Nine.issue,
    Holly.Home.Nine.Launch,Holly.Home.Nine.Launch]
  apply batchSame _ Holly.Home.Nine.outgoing u
  intro i b _
  change j+19*↑(19:Nat)≤i at b
  rw [Holly.Home.cold,Holly.Home.cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t v _
    rw [view,view]
    apply Holly.Home.Nine.armSame 1274
    intro d e f
    apply batchSame _ (Holly.Home.Nine.landing.safe false) f
    intro s w z
    change d+19*↑(5:Nat)≤s at w
    apply loadSame _ z
    intro k p q
    rw [spinCost] at p
    exact a k (by omega) q
  rfl

theorem targetPins (h : Pins x n y) :
    Pins (target x) (14782+n) (target y) := by
  intro j l u
  apply Strike.controlSame (p:=7) u (by rw [spinCost])
  intro r v w
  exact h r (by unfold Strike.length at v;omega) w

theorem primaryPins (h : Pins x n y) :
    Pins (primary x) (14915+n) (primary y) := by
  have f : StrikePort.lead.all Holly.guard=true := by
    change ([89832,13682]++Strike.second).all Holly.guard=true
    simp [StrikePort.guards,Strike.guards.2.2]
  intro j l u
  apply batchSame _ f u
  intro r b c
  change j+19*↑(7:Nat)≤r at b
  exact targetPins h r (by omega) c

theorem markerPins (h : Pins x n y) :
    Pins (marker x) (14915+n) (marker y) := by
  intro j l u
  apply loadSame _ u
  intro r b c
  rw [spinCost] at b
  exact targetPins h r (by omega) c

theorem packPins (cs : List Strike.Cmd) (h : Pins x n y) :
    Pins (Strike.pack cs x) (Strike.elapsed cs+n) (Strike.pack cs y) := by
  intro j l u
  apply Strike.packSame _ u
  intro r v w
  exact h r (by omega) w

def load (y : Row) := Duet.circuit Quartet.reset (path (finish y))

theorem loadPins (h : Pins x n y) : Pins (load x) (524288+n) (load y) := by
  have a := Duet.supplyPins Quartet.reset (primaryPins
    (packPins early (markerPins (packPins late (finishPins h)))))
  rw [lengths.1,lengths.2,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n by omega] at a
  exact a

end Rule30.Penta.Toll.East.StrikeGrid
