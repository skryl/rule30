import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanHigh
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRingsPeriod

/-! Program execution after an unknown departure. The new pair
marker physically gates one unit of charge, preserving all older lag.
Every continuation is compatible with the same prior test history. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Pay

open Rearm (West Machine)

def program (b : Bool) (s : RingScan.Tape) := setup b (store s)

theorem check (b : Bool) :
    ∃c,Field.Pair.Prime.parts (Pair.flag b) (wait b++pulse) c 951 stock=true := by
  cases b
  · exact ⟨_,active0⟩
  exact ⟨_,active1⟩

theorem fits : Pass stock 951 0 9 := by
  refine ⟨by decide,?_,?_⟩ <;> decide +kernel

variable {x : Row} {n p q k t w : Nat} {b : Bool} {s : RingScan.Tape}

theorem pass (l : 2≤n) (a : Pair.Signal x n p t (some b)) (g : Strip x n 951 w)
    (f : Pass w 951 p q) (e : phaseAt w p (t%29)%2^951=stock)
    (u : (q+t)%29=9) :
    Arrival x (n+951) q (t+age b) := by
  have y := (f.ready g a.prior e).piece l a.active (check b)
  have v : (9+age b)%29=0 := by unfold age;omega
  refine ⟨by omega,?_,?_⟩
  · intro j h
    by_cases d : j<t
    · exact f.carries g a.prior _ d
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt d)
    have z := y r (by simp [wait,Rearm.carrier];omega)
    rw [List.getElem_append_left (by simp [wait,Rearm.carrier];omega)] at z
    simp only [wait,Rearm.carrier,List.getElem_map,List.getElem_range] at z
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
    exact z.trans (clock_congr (by omega))
  intro i h
  have z := y (age b+i) (by simp [wait,Rearm.carrier];omega)
  rw [List.getElem_append_right (by simp [wait,Rearm.carrier]),
    Quad.Pulse.Beat.Toggle.trit,Ruler.add] at z
  simp only [wait,Rearm.carrier,List.length_map,List.length_range,Nat.add_sub_cancel_left] at z
  rw [Ruler.add x t]
  exact z

theorem spend (l : 2≤n) (a : Pair.Signal x n 0 (29*k) (some b))
    (e : West x n=store s) :
    Machine (frame x 687) (n+951) (k+b.toNat) s := by
  have g : Strip x n 951 stock := by
    intro i h
    rw [e,store,Rearm.prep,Rec.concat,if_pos h]
  have y := pass l a g fits (by rw [show 29*k%29=0 by omega];decide +kernel) (by omega)
  rw [show 29*k+age b=687+29*(k+b.toNat) by unfold age;omega] at y
  exact Rearm.common (by omega) y (Rearm.farther e)

theorem run (a : Machine x n k (program b s)) :
    Machine (frame x 2151) (n+3026) (k+b.toNat) s := by
  obtain ⟨_,_,f,u⟩ := charges (s:=store s) a
  have h := spend (by omega) f u
  rw [←Ruler.add] at h
  exact h

def stack : List Bool → RingScan.Tape → RingScan.Tape
  | [],s => s
  | b::v,s => program b (stack v s)

theorem reuse (v : List Bool) (a : Machine x n k (stack v s)) :
    Machine (frame x (2151*v.length)) (n+3026*v.length) (k+v.count true) s := by
  induction v generalizing x n k with
  | nil => simpa [stack,Ruler.origin] using a
  | cons b v ih =>
    have z := ih (run (b:=b) (s:=stack v s) a)
    rw [←Ruler.add] at z
    rw [List.length_cons,List.count_cons,show (if b==true then 1 else 0)=b.toNat
      by cases b <;> decide,
      show 2151*(v.length+1)=2151+2151*v.length by omega,
      show n+3026*(v.length+1)=n+3026+3026*v.length by omega,
      show k+(v.count true+b.toNat)=k+b.toNat+v.count true by omega]
    exact z

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Pay
end Rule30.LampStop.Carrier29.Rim
