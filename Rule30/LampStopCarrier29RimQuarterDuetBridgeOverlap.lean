import Rule30.LampStopCarrier29RimQuarterDuetBridgeChoice
import Rule30.LampStopCarrier29RimQuarterDuetBridgeSeparation

/-! The same alternating train can hide arbitrarily many unresolved
old instructions. For each n the two finite starts below have identical
train decisions forever. Already 14+52n of these decisions occur before
a first old hit in only one of the runs. Two arithmetic operations then
differ. A one-site intervention at that old hit changes both of them. -/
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

namespace Adjust.Quarter.Duet.Bridge.Overlap
open Rearm (Machine)
def invert : Bank := [(false,true)]
def word (n : Nat) (b : Bool) := b::List.replicate (7*n) false
def start (n : Nat) (b : Bool) := Witness.board invert (word n b)
def mark (n : Nat) := 427*n+106
def event (n : Nat) := 403185+1585024*n
def signTime (j : Nat) := 6936+30480*j
def location (j : Nat) : Int := -↑(9729+42185*j:Nat)
def pulse (j : Nat) := decide (j%2=0)
def toggle (n : Nat) (b : Bool) := Sentry.flip (frame (start n b) (event n)) 9719

theorem indexAt (n : Nat) (b : Bool) : Witness.index (word n b)=mark n+b.toNat := by
  cases b <;> simp [Witness.index,word,List.count_cons,List.count_replicate,mark] <;> omega

theorem firstAt (n : Nat) (b : Bool) :
    Sentry.First (start n b) 9719 (event n+3712*b.toNat) := by
  have g := (Witness.found invert (word n b)).1
  rw [Witness.date,indexAt,show Sentry.date (Tap.trial (mark n+b.toNat))=
    event n+3712*b.toNat by unfold Sentry.date Tap.trial event mark;omega] at g
  exact g

theorem switch (n : Nat) (b : Bool) :
    let x := start n b
    let t := event n
    let y := toggle n b
    (Sentry.firing (frame x t) 9719 ↔ b=false) ∧
    frame x (t+7) (-9729)=b ∧
    Tap.rest (frame x (t+8)) 9719=Tap.pulse b 0 ∧
    Tap.rest (frame x (t+9)) 9721=Tap.pulse b (Tap.input (mark n)) ∧
    (Sentry.firing y 9719 ↔ b=true) ∧
    frame y 7 (-9729)=(!b) ∧
    Tap.rest (frame y 7) 9719=0 ∧
    Tap.rest (frame y 8) 9721=Tap.input (mark n) ∧
    Tap.rest (frame y 8) 9719≠Tap.rest (frame x (t+8)) 9719 ∧
    Tap.rest (frame y 9) 9721≠Tap.rest (frame x (t+9)) 9721 := by
  have g := Witness.trialChoice invert (word n b) (mark n) (by rw [indexAt];omega)
  dsimp only at g
  have a : mark n=Witness.index (word n b) ↔ b=false := by rw [indexAt];cases b <;> simp
  have e : mark n<Witness.index (word n b) ↔ b=true := by rw [indexAt];cases b <;> simp
  rw [show decide (mark n<Witness.index (word n b))=b by cases b <;> simp [indexAt],
    show Sentry.date (Tap.trial (mark n))=event n by
      unfold mark event Tap.trial Sentry.date;omega] at g
  exact ⟨g.1.trans a,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1.trans e,g.2.2.2.2.2⟩

theorem tendency (n : Nat) (b : Bool) (j : Nat) :
    decide (0<value invert (Tap.trial (Witness.index (word n b))) j)=pulse j := by
  induction j with
  | zero =>
    rw [value,decide_eq_true (by unfold Tap.trial;omega)]
    rfl
  | succ j ih =>
    rw [value,Return.update,ih]
    have e : pulse (j+1)=(!pulse j) := by
      by_cases z : j%2=0
      · rw [pulse,pulse,decide_eq_true z,decide_eq_false (by omega)]
        rfl
      rw [pulse,pulse,decide_eq_false z,decide_eq_true (by omega)]
      rfl
    rw [e]
    cases pulse j <;> rfl

theorem timetable (j : Nat) :
    clockAt true invert j+moment (phase true j) 0=signTime j-6 := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [timeLaw,phase,show elapsed true invert=30422 by rfl,
      show elapsed false invert=30480 by rfl,show moment false 0=6988 by rfl]
    unfold signTime
    omega

theorem whereAt (j : Nat) : -↑(rayAt 2 invert j+9727:Nat)=location j := by
  rw [rayAt,show span invert=42185 by rfl,location]
  omega

theorem decision (n : Nat) (b : Bool) (j : Nat) :
    frame (start n b) (signTime j) (location j)=pulse j := by
  have g := (visit (Witness.launched invert (word n b)) j).2.1
  rw [rowAt,←Ruler.add,←Ruler.add,timetable,whereAt,tendency,
    show 6+(signTime j-6)=signTime j by unfold signTime;omega] at g
  exact g

theorem earlier (n j : Nat) (l : j<14+52*n) :
    signTime j<event n ∧
    frame (start n false) (signTime j) (location j)=pulse j ∧
    frame (start n true) (signTime j) (location j)=pulse j := by
  exact ⟨by unfold signTime event;omega,decision _ _ _,decision _ _ _⟩

end Adjust.Quarter.Duet.Bridge.Overlap
end Rule30.LampStop.Carrier29.Rim
