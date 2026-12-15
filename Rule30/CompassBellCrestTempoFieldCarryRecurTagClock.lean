import Rule30.CompassBellCrestTempoFieldCarryRecurCompare
import Rule30.CompassBellCrestTempoFieldCarryRecurTagDates

/-! The growing suffix gives a genuine oscillator of least period
298442 on the same absolute reporting column. Consecutive turns
differ at exactly three positions over the entire column. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
open Pulse (Word)
open Rule30.HiddenTile
open Two.Feedback.Five

def column (w : Word) (t : Nat) := run (seed w) (period*w.length+t) Oak.station

theorem tailFixed (w : Word) (k : Nat) (h : w.length≤k) :
    ground (menu w) (k+1)=ground (menu w) k :=
  Guarded.repeated (p:=stream (menu w)) (fun j g => congrArg turn (by
    rw [fresh w _ (by omega),fresh w _ (by omega)]))

theorem adjacent (w : Word) (k i : Nat) (h : w.length≤k) (l : i<period) :
    run (seed w) (period*(k+1)+i) Oak.station≠run (seed w) (period*k+i) Oak.station ↔
      gap i := by
  have a := (loaded w).1.live (k+1)
  have b := (loaded w).1.live k
  have g := a.1.covered
  have q := b.1.covered
  rw [tailFixed w (k+1) (by omega),fresh w (k+1) (by omega)] at g
  rw [fresh w k h] at q
  have f := compare g q l
  rw [a.2,b.2,(loaded w).2] at f
  have r : state (menu w) false (k+1)≠state (menu w) false k := by
    change current w (k+1)≠current w k
    rw [(alternates w k h).1]
    cases current w k <;> decide
  rw [and_iff_left r] at f
  rw [run_add,run_add (seed w) (period*k)]
  exact f

theorem discrepancy (w : Word) (t : Nat) :
    column w (t+period)≠column w t ↔ gap (t%period) := by
  have d := adjacent w (w.length+t/period) (t%period) (Nat.le_add_right _ _) (by unfold period;omega)
  rw [show period*(w.length+t/period+1)+t%period=period*w.length+(t+period) by
    unfold period;omega,show period*(w.length+t/period)+t%period=period*w.length+t by
    unfold period;omega] at d
  exact d

theorem oscillates (w : Word) (i : Nat) : column w (i+298442)=column w i := by
  have g := discrepancy w i
  have h := discrepancy w (i+period)
  rw [show (i+period)%period=i%period by unfold period;omega] at h
  rw [show i+298442=i+period+period by unfold period;omega]
  have z := h.trans g.symm
  clear h g
  generalize column w (i+period+period)=a at z ⊢
  generalize column w (i+period)=b at z
  generalize column w i=c at z ⊢
  cases a <;> cases b <;> cases c <;> simp_all

theorem least (w : Word) (d : Nat) (p : 0<d)
    (h : ∀i,column w (i+d)=column w i) : 298442≤d := by
  have e (i : Nat) (z : gap (i%period)) : gap ((i+d)%period) := by
    have t := discrepancy w (i+d)
    rw [show i+d+period=i+period+d by omega,h,h] at t
    exact t.mp ((discrepancy w i).mpr z)
  have a := e 9228 (by decide)
  have b := e 9232 (by decide)
  have r := h 9228
  have g : d≠period := by
    intro l
    rw [l] at r
    exact ((discrepancy w 9228).mpr (by decide)) r
  unfold gap period at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
