import Rule30.LampStopCarrier29RimQuarterDuetBridgeLogicWriteLow
import Rule30.LampStopCarrier29RimQuarterDuetBridgeLogicWriteHigh
import Rule30.LampStopCarrier29RimQuarterDuetBridgeLogicPayLow
import Rule30.LampStopCarrier29RimQuarterDuetBridgeLogicPayHigh

/-! A fixed-duration logical instruction on either incoming
marker. The output marker changes before any possible change of
date. The same physical bit then controls a one-unit charge. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Logic

theorem verify (a b : Bool) : ∃c,Field.Pair.Prime.parts (Pair.flag a)
    (marked (output a b)) c 763 (plate b)=true := by
  cases b
  · cases a
    · exact ⟨_,ok0⟩
    exact ⟨_,ok1⟩
  cases a
  · exact ⟨_,Pair.Twist.checkedLow⟩
  exact ⟨_,Pair.Twist.checkedHigh⟩

theorem payment (a : Bool) :
    ∃c,Field.Pair.Prime.parts (Pair.flag a) (paid a) c 903 tail=true := by
  cases a
  · exact ⟨_,ok2⟩
  exact ⟨_,ok3⟩

variable {x : Row} {n p q t w k : Nat} {a b : Bool}

theorem gate (l : 2≤n) (f : Pair.Signal x n p t (some a)) (g : Strip x n 763 w)
    (c : Pass w 763 p q) (e : phaseAt w p (t%29)%2^763=plate b) (u : (q+t)%29=7) :
    Pair.Signal x (n+763) q (t+573) (some (output a b)) := by
  have h := (c.ready g f.prior e).piece l f.active (verify a b)
  refine compose q t 7 (c.carries g f.prior) u ?_
  obtain ⟨v,z⟩ := Pair.Twist.pass (b:=(!output a b)) (x:=frame x t) (n:=n+763) (by
    rw [Pair.Twist.report,Bool.not_not]
    exact h)
  rw [Bool.not_not] at z
  exact ⟨by decide,v,z⟩

theorem pay (l : 2≤n) (f : Pair.Signal x n p t (some a)) (g : Strip x n 903 w)
    (c : Pass w 903 p q) (e : phaseAt w p (t%29)%2^903=tail) (u : (q+t)%29=7) :
    Arrival x (n+903) q (t+age a) := by
  have y := (c.ready g f.prior e).piece l f.active (payment a)
  unfold paid at y
  have v : (7+age a)%29=0 := by unfold age;omega
  refine ⟨by omega,?_,?_⟩
  · intro j h
    by_cases d : j<t
    · exact c.carries g f.prior _ d
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt d)
    have z := y r (by simp [Rearm.carrier];omega)
    rw [List.getElem_append_left (by simp [Rearm.carrier];omega)] at z
    simp only [Rearm.carrier,List.getElem_map,List.getElem_range] at z
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
    exact z.trans (clock_congr (by omega))
  intro i h
  have z := y (age a+i) (by simp [Rearm.carrier];omega)
  rw [List.getElem_append_right (by simp [Rearm.carrier]),
    Quad.Pulse.Beat.Toggle.trit,Ruler.add] at z
  simp only [Rearm.carrier,List.length_map,List.length_range,Nat.add_sub_cancel_left] at z
  rw [Ruler.add x t]
  exact z

open Rearm (West)

def apply (b : Bool) (s : RingScan.Tape) :=
  Rearm.prep (plate b) 763 (Rearm.carrier 7 573) s

def close (s : RingScan.Tape) := Rearm.prep tail 903 (Rearm.carrier 7 631) s

def stock : List Bool → RingScan.Tape → RingScan.Tape
  | [],s => close s
  | b::u,s => apply b (stock u s)

def eval : List Bool → Bool → Bool
  | [],a => a
  | b::u,a => eval u (output a b)

variable {s : RingScan.Tape}

theorem step (l : 2≤n) (f : Pair.Signal x n 0 (29*k) (some a)) (h : West x n=apply b s) :
    Pair.Signal (frame x 573) (n+763) 0 (29*k) (some (output a b)) ∧
    West (frame x 573) (n+763)=s := by
  have r : Strip x n 763 (plate b) := by
    intro i d
    rw [h,apply,Rearm.prep,Rec.concat,if_pos d]
  have y := gate l f r (pass b) (b:=b) (by
    rw [show 29*k%29=0 by omega]
    cases b <;> decide +kernel) (by omega)
  rw [Nat.add_comm (29*k)] at y
  exact Pilot.ready (by omega) y (Rearm.farther h)

theorem finish (l : 2≤n) (f : Pair.Signal x n 0 (29*k) (some a)) (h : West x n=close s) :
    Rearm.Machine (frame x 631) (n+903) (k+a.toNat) s := by
  have r : Strip x n 903 tail := by
    intro i d
    rw [h,close,Rearm.prep,Rec.concat,if_pos d]
  have y := pay l f r settle (by rw [show 29*k%29=0 by omega];decide +kernel) (by omega)
  rw [show 29*k+age a=631+29*(k+a.toNat) by unfold age;omega] at y
  exact Rearm.common (by omega) y (Rearm.farther h)

theorem execute (u : List Bool) (l : 2≤n) (f : Pair.Signal x n 0 (29*k) (some a))
    (h : West x n=stock u s) :
    Pair.Signal (frame x (573*u.length)) (n+763*u.length) 0 (29*k) (some (eval u a)) ∧
    Rearm.Machine (frame x (573*u.length+631)) (n+763*u.length+903)
      (k+(eval u a).toNat) s := by
  induction u generalizing x n a with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Ruler.origin,eval]
    exact ⟨f,finish l f h⟩
  | cons b u ih =>
    obtain ⟨g,c⟩ := step (b:=b) (s:=stock u s) l f h
    have y := ih (by omega) g c
    rw [←Ruler.add,←Ruler.add] at y
    rw [List.length_cons,eval,
      show 573*(u.length+1)=573+573*u.length by omega,
      show n+763*(u.length+1)=n+763+763*u.length by omega,
      Nat.add_assoc 573]
    exact y

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Logic
end Rule30.LampStop.Carrier29.Rim
