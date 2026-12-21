import Rule30.LampStopCarrier29RimQuarterDuetBridgeDecoder
import Rule30.LampStopCarrier29RimQuarterDuetBridgeFlow

/-! An interface for a moving marker, its high operand and a program
of physical unary gates ending in a paired bank. The two optional edits
test whether each signal is used. The ordinary trajectory runs with both
edits disabled. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
open Rearm (West)

structure Controller where
  span : Nat
  time : Nat
  run : Bool → Bool
  store : RingScan.Tape → RingScan.Tape
  relay {x : Row} {n r : Nat} {b : Bool} {s : RingScan.Tape}
    (m : 2≤n) (a : Tap.Working x n r b) (w : West (frame x 8) (n+11)=store s)
    (stamp force : Bool) :
      let z := frame (Mediator.atHigh x n stamp force) time
      Pair.Signal z (n+span) 0 0 (some (run (decide (0<r) ^^ stamp ^^ force))) ∧
      West z (n+span)=s

def direct : Controller where
  span := 492
  time := 356
  run := id
  store := Mediator.receiver
  relay m a w stamp force := (Mediator.transfer m a w stamp force).2.2

def programmed (cs : List Line.Command) : Controller where
  span := 413+176*cs.length
  time := 84+88*cs.length+177
  run := Line.eval cs
  store s := Line.line Line.header (Line.load cs (Line.receiver s))
  relay {x n r b s} _ a w stamp force := by
    have g := (Line.start a w stamp force).execute
    have f := Line.receive (by omega) g.token g.west
    rw [←Ruler.add,←Ruler.add,
      show n+179+176*cs.length+234=n+(413+176*cs.length) by omega] at f
    exact f

end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
