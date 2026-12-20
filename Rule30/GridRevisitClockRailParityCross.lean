import Rule30.GridRevisitClockRailParityCrossTransmit

/-!
A rear zero test writes the actual parity register at the opposite end.
Neither branch discards the front count. The marker next controls
a +1 or hold on that same count in 495 additional steps.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

variable {x s : Tape} {n i j : Nat} {b : Bool}

theorem relay (hn : 2≤n) (h : Primed x n gateClock (15*i+426) lead)
    (w : Window x n 145 (gate b).testBit) :
    Primed x (n+145) pulse (15*(i+35)) (Turn.lead b) := by
  rw [show 15*(i+35)=15*i+426+99 by omega]
  cases b
  · exact Primed.advance hn Empty.proof h w
  · exact Primed.advance hn Full.proof h w

theorem forward (hn : 2≤n) (h : Primed (steps x 15) n gateClock (15*i+426) lead)
    (e : At (steps x 15) n gateClock) (d : drop x n=line b s) :
    Primed (steps x 540) (n+145) pulse (15*i) (Turn.lead b) ∧
    drop (steps x 540) (n+145)=s := by
  have u : Window x n 145 (gate b).testBit := fun a l => (congrFun d a).trans (if_pos l)
  have z : trace (steps x 15) n 15=gateClock := e
  have w : Window (steps x 15) n 145 (gate b).testBit := by
    intro a l
    change drop (steps x 15) n a=_
    rw [Repeat.before,z,Counter.fillLocalMany (x:=drop x n) (y:=(gate b).testBit) u _ a l]
    exact (stable b).2 ⟨a,l⟩
  have y := relay hn h w
  have q : trace (steps x 15) (n+145) 15=pulse := (stable b).sweep w e
  have k := Renew.prefixTrain (r:=35) (AndWave.exactFront y) (by omega)
  have t : trace (steps x 540) (n+145) 540=train pulse [] 36 := by
    rw [show steps x 540=steps (steps x 15) (15*35) from steps_add x 15 (15*35),
      show (540:Nat)=15*35+15 by rfl,Profile.join,k,reverse_cancel,q]
    exact (append_train pulse 35 1).symm
  refine ⟨?_,?_⟩
  · rw [show (540:Nat)=15+15*35 by rfl,steps_add]
    exact consume (by decide) y
  rw [Repeat.before,t,Rec.split,d,line,Guard.pad,Rec.tail,Repeat.packed]

theorem route (hn : 2≤n) (p : 0<i) (h : Joint (steps x 77) n i j false)
    (w : Window (steps x 77) n 520 extension.testBit) (d : drop x (n+520)=wire s) :
    Primed (steps x 541) (n+665) pulse (15*i) (Turn.lead (j != 0)) ∧
    drop (steps x 541) (n+665)=s := by
  obtain ⟨v,u⟩ := present hn p h w
  rw [show (541:Nat)=1+540 by rfl,steps_add]
  rw [show (16:Nat)=1+15 by rfl,steps_add] at v u
  exact forward (by omega) v u (port h w d)

theorem add (hn : 2≤n) (p : 0<i) (h : Joint (steps x 77) n i j false)
    (w : Window (steps x 77) n 520 extension.testBit)
    (d : drop x (n+520)=wire (Guard.tail false s)) :
    Primed (steps x 1036) (n+1378) pulse (15*(i+(j != 0).toNat)) (Turn.lead (j != 0)) ∧
    drop (steps x 1036) (n+1378)=s := by
  obtain ⟨q,z⟩ := route hn p h w d
  rw [show (1036:Nat)=541+15*Guard.spend false by rfl,steps_add]
  exact Guard.arithmetic (by omega) q z (Nat.zero_le _)

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
