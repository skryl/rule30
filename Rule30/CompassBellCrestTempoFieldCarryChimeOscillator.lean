import Rule30.CompassBellCrestTempoFieldCarryChimeSignal

/-! Both the reporting and silent branches are stationary periodic
oscillators. Every bit of the entire column repeats exactly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Rule30.HiddenTile
open Two.Feedback.Five

def column (w : Word) (t : Nat) := run (seed w) (period*w.length+t) Oak.station

theorem tailFixed (w : Word) (k : Nat) (h : w.length≤k) :
    Recur.ground (menu w) (k+3)=Recur.ground (menu w) k :=
  Guarded.repeated (p:=stream (menu w)) (fun j g => congrArg turn (periodMenu w _ (by omega)))

theorem value (w : Word) (k : Nat) (g : w.length≤k) :
    current w k=if (k-w.length)%3=2 then !root w else root w := by
  let n := (k-w.length)/3
  have p : visit w n≤k ∧ k<visit w n+3 := by unfold visit n;omega
  rcases show k=visit w n ∨ k=visit w n+1 ∨ k=visit w n+2 by omega with h|h|h
  · rw [h,(returns w n).1,if_neg (by unfold visit;omega)]
  · rw [h,(selectors w n).1,if_neg (by unfold visit;omega)]
  rw [h,(selectors w n).2,if_pos (by unfold visit;omega)]

theorem again (w : Word) (k : Nat) (h : w.length≤k) :
    current w (k+3)=current w k := by
  rw [value w k h,value w _ (by omega),show (k+3-w.length)%3=(k-w.length)%3 by omega]

theorem turns (w : Word) (k i : Nat) (h : w.length≤k) (l : i<period) :
    run (seed w) (period*(k+3)+i) Oak.station=run (seed w) (period*k+i) Oak.station := by
  have a := (loaded w).1.live (k+3)
  have b := (loaded w).1.live k
  have g := a.1.covered
  have q := b.1.covered
  rw [show k+3+1=k+1+3 by omega,tailFixed w (k+1) (by omega),periodMenu w k h] at g
  have f := Recur.compare g q l
  have z := again w k h
  unfold current at z
  rw [a.2,b.2,(loaded w).2,z] at f
  rw [run_add,run_add (seed w) (period*k)]
  exact Classical.byContradiction fun p => (f.mp p).2 rfl

theorem oscillates (w : Word) (t : Nat) : column w (t+447663)=column w t := by
  have d := turns w (w.length+t/period) (t%period) (Nat.le_add_right _ _) (by unfold period;omega)
  rw [show period*(w.length+t/period+3)+t%period=period*w.length+(t+447663) by
    unfold period;omega,show period*(w.length+t/period)+t%period=period*w.length+t by
    unfold period;omega] at d
  exact d

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
