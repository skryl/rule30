import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortApply

/-! The common increment, programmed four-digit arithmetic, two subsequent
operations and a live job stream share one unmodified trajectory. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 7200
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

attribute [local irreducible] Rule30.run Ruler.frame
open LampStop.Quint
open Wire.Stream (Feed)
namespace Channel

def inlet (f : Feed) := target (Pin.prepare (Stream.west f) 36 Pin.route) 36
def seed (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) :=
  row d w j p q (inlet f)
def shift (d : Nat) (w : List Bool) := mark d w-36
def fixed (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) :=
  Sensor.translate (seed d w j p q f) (shift d w)
def ready (d : Nat) (w : List Bool) := event d w+90

theorem pin (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) :
    Pin.Inlet (run (fixed d w j p q f) (event d w)) 36
      (Pin.prepare (Stream.west f) 36 Pin.route) (bit w j p q) := by
  have h := execute d w j p q (inlet f)
  dsimp only at h
  rw [h.1] at h
  constructor
  · rw [fixed,Sensor.move,shift,show 36+(mark d w-36)=mark d w by omega]
    exact h.2.2.1
  intro i l
  have g := congrFun h.2.2.2 (36-i-1).toNat
  change frame _ _ (-↑(ray d+1+(36-i-1).toNat:Nat))=inlet f (36-i-1).toNat at g
  rw [Ruler.frame,inlet,target,show 36-↑(36-i-1).toNat-1=i by omega] at g
  rw [fixed,Sensor.move,show i+shift d w=
    -↑(ray d+1+(36-i-1).toNat:Nat)+↑(event d w) by unfold shift mark;omega]
  exact g

theorem initial (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) :
    Wire.Stream.Ready (run (fixed d w j p q f) (ready d w)) f 0 0 (bit w j p q) := by
  have g := Pin.convert (pin d w j p q f)
  rw [←run_add,show (36:Int)-36=0 by decide] at g
  exact g

theorem live (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) (i : Nat) :
    let x := seed d w j p q f
    let b := Wire.Stream.value f 0 (bit w j p q) i
    run x (ready d w+522*i) (-208*↑i-4+shift d w)=b ∧
    run x (ready d w+(522*i+42)) (Stream.point i+shift d w)=(b ^^ (f i).operand) := by
  have g := Wire.Stream.command (initial d w j p q f) i
  rw [←run_add,←run_add,fixed,Sensor.move,Sensor.move] at g
  simpa only [Stream.point,Int.zero_sub,Int.neg_mul,Nat.zero_add] using g

/-- All offsets let the first generated western instruction occur before the
final displaced sum whenever the processor starts high. -/
theorem ordering (d : Nat) (w : List Bool) (j : Nat) (p q : Bool)
    (h : bit w j p q=true) :
    ready d w+42+28≤tick d w j (p&&q) := by
  have g := early d (count w j) (p&&q) h
  unfold ready event tick
  omega

theorem parallel (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) :
    let x := seed d w j p q f
    let a := command w j x
    let m := count w j
    a=(p&&q) ∧ Uses (frame x (startAt d w j)) (width d) m a ∧
    Register (run x (tick d w j a)) (site d w j a) (sum d m a) a ∧
    ∀i,run x (ready d w+(522*i+42)) (Stream.point i+shift d w)=
      (Wire.Stream.value f 0 (high m a) i ^^ (f i).operand) := by
  have h := execute d w j p q (inlet f)
  refine ⟨h.1,?_,action h.2.1,?_⟩
  · dsimp only [seed]
    rw [h.1]
    exact (before d w j p q _).live
  dsimp only [seed]
  rw [h.1]
  exact fun i => (live d w j p q f i).2

end Channel

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
