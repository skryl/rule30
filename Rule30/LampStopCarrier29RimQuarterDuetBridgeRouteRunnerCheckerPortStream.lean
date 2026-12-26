import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortQuint
import Rule30.LampStopQuintWireLoop

/-! Repeated live instructions on the same orbit as the arithmetic
receiver. Calling the diagnostic does not enter the ordinary execution. -/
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
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

open LampStop.Quint
open Wire.Stream (Feed)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

namespace Stream

def west (f : Feed) := Wire.Stream.stock f 0 0
def seed (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) :=
  host w j p q 0 (west f)
def altered (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) :=
  opposite w j p q 0 (west f)
def date (w : List Bool) (i : Nat) := ready w+(522*i+42)
def point (i : Nat) := -208*(i:Int)-30

theorem initial (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) :
    Wire.Stream.Ready (run (seed w j p q f) (ready w)) f 0 0 (bit w j p q) :=
  launch w j p q 0 (west f)

theorem alteredReady (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) :
    Wire.Stream.Ready (run (altered w j p q f) 90) f 0 0 (!bit w j p q) :=
  redirected w j p q 0 (west f)

theorem live (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) (i : Nat) :
    let x := seed w j p q f
    let b := Wire.Stream.value f 0 (bit w j p q) i
    run x (ready w+522*i) (-208*↑i-4)=b ∧
    run x (date w i) (point i)=(b ^^ (f i).operand) := by
  dsimp only [date,point]
  rw [run_add,run_add (seed w j p q f)]
  simpa only [Int.zero_sub,Int.neg_mul,Nat.zero_add] using
    Wire.Stream.command (initial w j p q f) i

/-- The raw generated instruction supplies the next input. A separate
diagnostic flip of the early test changes every such instruction. -/
theorem feedback (w : List Bool) (j : Nat) (p q : Bool) (v : Wire.Stream.Bits) (i : Nat) :
    let x := seed w j p q (Wire.Stream.relay v)
    let d := run x (date w i) (point i)
    d=run x (ready w+522*(i+1)) (-208*↑(i+1:Nat)-4) ∧
    run x (date w (i+1)) (point (i+1))=(d ^^ v (i+1)) ∧
    run (altered w j p q (Wire.Stream.relay v)) (90+(522*i+42)) (point i)=(!d) := by
  have flip (b : Bool) (n : Nat) :
      Wire.Stream.value (Wire.Stream.relay v) 0 (!b) n=(!Wire.Stream.value (Wire.Stream.relay v) 0 b n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Wire.Stream.value,Wire.Stream.value,ih,Wire.Job.result,Wire.Job.result,Wire.Stream.relay]
      simp
  dsimp only
  rw [(live w j p q (Wire.Stream.relay v) i).2,(live w j p q (Wire.Stream.relay v) (i+1)).1,
    (live w j p q (Wire.Stream.relay v) (i+1)).2,run_add (altered w j p q (Wire.Stream.relay v))]
  have u := (Wire.Stream.command (alteredReady w j p q (Wire.Stream.relay v)) i).2
  rw [flip,Nat.zero_add,show (0:Int)-208*↑i-30=point i by unfold point;omega] at u
  rw [u]
  simp [Wire.Stream.value,Wire.Job.result,Wire.Stream.relay]

/-- Any computed command can be consumed by a general job. -/
theorem changed (w : List Bool) (j : Nat) (p q : Bool) (f : Feed) (i : Nat) (d : Bool) :
    let x := seed w j p q f
    let y := HiddenTile.Relay.put (run x (date w i)) (point i) d
    Wire.Stream.Ready (run y 480) f (i+1) (-208*↑(i+1:Nat))
      (Wire.response (f i).table (Wire.Stream.value f 0 (bit w j p q) i) d) := by
  have h := Wire.Stream.redirect (initial w j p q f) i d
  rw [Wire.forced,←run_add,Nat.zero_add,show 0-208*(i:Int)-30=point i by unfold point;omega,
    show 0-208*(i:Int)-208= -208*↑(i+1:Nat) by omega] at h
  exact h

end Stream

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
