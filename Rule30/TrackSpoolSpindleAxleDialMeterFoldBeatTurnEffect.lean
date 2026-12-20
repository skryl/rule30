import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnLive
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardSignal

/-!
The stationary alarm and moving register use the same generated
site. Even keeping the initial three register digits unchanged,
an edit at that site switches the following transition 6→7 to 6→1.
This distinction is visible again every eight visits.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
open LampStop.Borrow.Toggle
open Guard.Octet (runReg)
set_option maxHeartbeats 1250000
set_option maxRecDepth 4400

variable {z w : Row} {n k r : Nat} {v x y a : Bool}

theorem outputs (n : Nat) (v x y : Bool) :
    let u := board (Contact.program [.read]) n v x y
    Rule30.run u 1 7=result x y ∧
    (∀t, Probe.detector.fires (Rule30.run u t) ↔ t=194 ∧ result x y=true) ∧
    (∀d t, Probe.detector.fires (Rule30.run (trial u d) t) ↔ t=193 ∧ d=true) ∧
    (∀k,k≤n → Rule30.run u (tick 1 k) (siteAt k+2)=(x || y)) ∧
    ∀d k,k≤n → Rule30.run (trial u d) (tick 0 k) (siteAt k+2)=(!d) := by
  have h := live (Contact.program [.read]) n v x y
  refine ⟨h.land.data,Guard.one h.land,
    fun d=>Guard.one (branch _ _ _ _ _ d).land,?_,fun d k l=>(Control.read (branch _ _ _ _ _ d) l).2.1⟩
  intro k l
  exact (h.read l).2.1.trans (Bool.not_not _)

theorem period (a : Bool) (k : Nat) : value false false a (8*k)=6 := by
  unfold value
  induction k with
  | zero => cases a <;> rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    have u (n : Nat) : runReg (!false) (!a) (register false false a) (8*k+n)=
        runReg (!false) (!a) 6 n := by
      induction n with
      | zero => exact ih
      | succ n e => rw [Nat.add_succ,runReg,e,runReg]
    rw [u]
    cases a <;> rfl

theorem follow (a : Bool) (k : Nat) :
    (value false false a (8*k+1)).val = if a then 7 else 1 := by
  have t := period a k
  unfold value at t ⊢
  rw [runReg,t]
  cases a <;> rfl

def number (z : Row) (r k : Nat) := Dual.state (Rule30.run z (tick r k)) (siteAt k)

theorem effect (w : Row) (v : Bool) (l : 8*k+1≤n) :
    let u := board w n v false false
    let d := trial u false
    number u 1 (8*k)=6 ∧ number d 0 (8*k)=6 ∧
      number u 1 (8*k+1)=7 ∧ number d 0 (8*k+1)=1 := by
  have h := live w n v false false
  have g := branch w n v false false false
  have e := (h.read (k:=8*k) (by omega)).1
  have t := (g.read (k:=8*k) (by omega)).1
  have a := (h.read l).1
  have b := (g.read l).1
  rw [period] at e t
  rw [follow] at a b
  exact ⟨e,t,a,b⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
