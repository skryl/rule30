import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerWheel

/-! The corrected high bit, low bit and command
meet on four adjacent cells. Rule 30 consumes their NAND and
XOR, restoring the old high digit and writing the new low digit. -/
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
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial
open Meter (strip)
variable {x : Row} {n : Nat} {a d e : Bool}

def raised (a d e : Bool) := e ^^ (d && a)
def after (a d e : Bool) := advance (Checker.active a) (reg a d e)
theorem table (a d e : Bool) :
    (after a d e).testBit 7=raised a d e ∧ (after a d e).testBit 6=(!d) ∧
    (after a d e).testBit 5=(!a) ∧ (after a d e).testBit 4=(!a) := by
  cases a <;> cases d <;> cases e <;> decide +kernel

structure Addition (x : Row) (n : Nat) (a d e : Bool) : Prop where
  high : strip (frame x 5) n 7=raised a d e
  old : strip (frame x 5) n 6=(!d)
  command : strip (frame x 5) n 5=(!a)
  copy : strip (frame x 5) n 4=(!a)
  restore : strip (frame x 6) n 7=(!e)
  write : strip (frame x 6) n 6=(d ^^ a)

theorem add (g : Strip x n 8 (reg a d e)) (h : Shows x n (Checker.active a)) :
    Addition x n a d e := by
  have y := g.apply h
  rw [show (Checker.active a).length=5 by cases a <;> decide] at y
  change ∀i<8,strip (frame x 5) n i=(after a d e).testBit i at y
  obtain ⟨u,v,b,c⟩ := table a d e
  rw [←y 7 (by decide)] at u
  rw [←y 6 (by decide)] at v
  rw [←y 5 (by decide)] at b
  rw [←y 4 (by decide)] at c
  refine ⟨u,v,b,c,?_,?_⟩
  · rw [Ruler.add x 5 1,Meter.Packet.tick _ _ 5,u,v,b]
    cases a <;> cases d <;> cases e <;> rfl
  rw [Ruler.add x 5 1,Meter.Packet.tick _ _ 4,v,b,c]
  cases a <;> cases d <;> rfl

theorem digits (m : Nat) (a : Bool) :
    low (m+a.toNat)=(low m ^^ a) ∧
    upper (m+a.toNat)=raised a (low m) (upper m) := by
  cases a <;> simp [upper,low,raised] <;>
    by_cases d : m%2=1 <;> by_cases e : m/2%2=1 <;> simp [d,e] <;> omega

theorem Addition.read (m : Nat) (g : Addition x n a (low m) (upper m)) :
    strip (frame x 5) n 7=upper (m+a.toNat) ∧
    strip (frame x 6) n 6=low (m+a.toNat) ∧
    strip (frame x 6) n 7=(!upper m) :=
  ⟨g.high.trans (digits m a).2.symm,g.write.trans (digits m a).1.symm,g.restore⟩
end Dial
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
