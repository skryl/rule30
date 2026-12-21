import Rule30.LampStopCarrier29RimQuarterDuetBridgeLogicGates
import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanCommand

/-! Propagating a marker as a variable displacement.
The width and the common delay are independent of its value.
An equally long return after a complement cancels the variation
without destroying the bit. The intermediate contact is physical. -/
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
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route

open Rearm (West)

def line : Nat → RingScan.Tape → RingScan.Tape
  | 0,s => s
  | r+1,s => Rearm.prep Pair.Op.use.start 481 (Rearm.carrier 4 344) (line r s)

def turn (s : RingScan.Tape) := Logic.apply true s

def back (r : Nat) (s : RingScan.Tape) :=
  line r (turn (line r (turn s)))

def port (s : RingScan.Tape) :=
  Rearm.prep Pair.Op.release.start 199 (Rearm.carrier 1 138) s

structure Live (x : Row) (n k : Nat) (b : Bool) (s : RingScan.Tape) : Prop where
  space : 2≤n
  pulse : Pair.Signal x n 0 (29*k) (some b)
  west : West x n=s

variable {x : Row} {n k r : Nat} {b : Bool} {s : RingScan.Tape}

theorem Live.bit (g : Live x n k b s) : frame x (29*k) (1-↑n)=(!b) := g.pulse.contact.1

theorem Live.flip (g : Live x n k b (turn s)) :
    Live (frame x 573) (n+763) k (!b) s := by
  have z := Logic.step (b:=true) (s:=s) g.space g.pulse g.west
  rw [Logic.output,Bool.and_true] at z
  exact ⟨by omega,z.1,z.2⟩

theorem Live.next (g : Live x n k b (line (r+1) s)) :
    Live (frame x 344) (n+481) (k+b.toNat) b (line r s) := by
  have h := g.west
  rw [line] at h
  have v : Pair.Slot x n 0 .use := by
    intro i d
    change West x n i=_
    rw [h,Rearm.prep,Rec.concat,if_pos (show i<481 from d)]
    rfl
  have y := Pair.useBit g.pulse g.space v
  rw [show 29*k+(344+29*b.toNat)=344+29*(k+b.toNat) by omega] at y
  obtain ⟨z,e⟩ := Pilot.ready (by omega) y (Rearm.farther h)
  exact ⟨by omega,z,e⟩

theorem Live.travel (g : Live x n k b (line r s)) :
    Live (frame x (344*r)) (n+481*r) (k+r*b.toNat) b s := by
  induction r generalizing x n k with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Ruler.origin]
    exact g
  | succ r ih =>
    have y := ih g.next
    rw [←Ruler.add] at y
    rw [Nat.succ_mul r b.toNat,
      show 344*(r+1)=344+344*r by omega,
      show n+481*(r+1)=n+481+481*r by omega,
      show k+(r*b.toNat+b.toNat)=k+b.toNat+r*b.toNat by omega]
    exact y

theorem Live.balance (g : Live x n k b (back r s)) :
    Live (frame x (688*r+1146)) (n+962*r+1526) (k+r) b s := by
  unfold back at g
  have y := g.travel.flip.travel.flip
  rw [←Ruler.add,←Ruler.add,←Ruler.add,Bool.not_not,
    show 344*r+(573+(344*r+573))=688*r+1146 by omega,
    show n+481*r+763+481*r+763=n+962*r+1526 by omega,
    show k+r*b.toNat+r*(!b).toNat=k+r by cases b <;> simp] at y
  exact y

theorem Live.gate (g : Live x n k b (port s)) :
    Arrival (frame x 138) (n+199) 23 (6+29*k) ∧ West (frame x 138) (n+199)=s := by
  have v : Pair.Slot x n 0 .release := by
    intro i d
    change West x n i=_
    rw [g.west,port,Rearm.prep,Rec.concat,if_pos (show i<199 from d)]
    rfl
  have y := Pair.release g.pulse g.space v
  have q : Before x (n+199) 1 138 := fun i l => y.prior i (by omega)
  have f := Rearm.release (by omega) q.seen (Rearm.farther g.west)
  simp only [Rearm.carrier,List.length_map,List.length_range] at f
  refine ⟨⟨by omega,?_,?_⟩,f⟩
  · intro i d
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (y.prior _ (by omega)).trans (clock_congr (by omega))
  rw [←Ruler.add,show 138+(6+29*k)=29*k+144 by omega]
  exact y.active

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
