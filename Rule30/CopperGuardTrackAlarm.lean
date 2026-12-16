import Rule30.CopperGuardTrackOrbit

/-!
A genuine first report or all-time silence at the fixed pair.
There is no dependence of the detector on any launch rank,
phase, moving offset or timer. Only the installation is scheduled.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

variable (d : Driver) (P w : Word) {h s : Nat} (a : 10≤h) (l : w.length=size h)

theorem noEarly (t : Nat) (r : t<due d P w a) :
    ¬Watched.alarm.fires (run (boot d P w a l) t) := by
  change ¬Watched.alarm.fires (run (run (row d P w a) (date d P w a 0)) t)
  rw [←run_add]
  apply (rig d P w a).noPremature
  change _<alarm d P w a
  unfold due at r;omega

theorem reported (z : chosen w h=false) :
    Watched.Control.First (boot d P w a l) (due d P w a) := by
  have g := Nat.lt_trans (ready d P w a l) (after _)
  refine ⟨?_,noEarly d P w a l⟩
  rw [due,alarm,later _ _ _ _ l _ (Nat.le_of_lt g)]
  exact ((rig d P w a).report (by rw [(answer _ _ _ _).1,z];rfl)).1

theorem silent (z : chosen w h=true) (t : Nat) :
    ¬Watched.alarm.fires (run (boot d P w a l) t) := by
  change ¬Watched.alarm.fires (run (run (row d P w a) (date d P w a 0)) t)
  rw [←run_add]
  exact (rig d P w a).never (by rw [(answer _ _ _ _).1,z];rfl) _

theorem observed :
    Watched.alarm.eventually (boot d P w a l) ↔ chosen w h=false := by
  cases e : chosen w h
  · exact iff_of_true ⟨_,(reported d P w a l e).1⟩ rfl
  exact iff_of_false (fun ⟨t,m⟩ => silent d P w a l e t m) (by decide)

theorem correct (a : 10≤h) (l : w.length=size h) (A : TrackSignal.Anchor P s) :
    Watched.alarm.eventually ((encoding d P).row w) ↔
      Halts CTS.next CTS.halted (CTS.initial (source P) (input w)) := by
  rw [installed d P w a l,observed,exactStop P w A l]

theorem exhausted (z : chosen w h=false) :
    shows d P w a l (finish P w h) [] ∧
      time d P w a (finish P w h)<due d P w a ∧
      Watched.Control.First (boot d P w a l) (due d P w a) := by
  obtain ⟨f,g⟩ := forty P w l z
  refine ⟨(unique _ _ _ _ _ _ f _ _).mpr ⟨rfl,g.symm⟩,?_,reported _ _ _ _ _ z⟩
  have r := early d P w a l z
  have u := ready d P w a l
  have e : (rig d P w a).opening<alarm d P w a := after _
  unfold time due
  omega

theorem recurring (z : chosen w h=true) (A : TrackSignal.Anchor P s) (j : Nat) :
    shows d P w a l (schedule P w (h+2+j*(s+2))) (input P) ∧
    ∀t,¬Watched.alarm.fires (run (boot d P w a l) t) := by
  have g : liveAt P w (schedule P w (h+2+j*(s+2))) :=
    fun i _ u => Bool.false_ne_true (Eq.trans ((exactStop _ _ A l).mp ⟨i,u⟩).symm z)
  refine ⟨(unique _ _ _ _ _ _ g _ _).mpr ⟨rfl,?_⟩,silent _ _ _ _ _ z⟩
  rw [runTo,Machine.advance,TrackSignal.choose P w h _ l (get w l),z,
    show Track.emit P true=P from rfl,TrackSignal.repeats A]
  rfl

end Rule30.Copper.GuardTrack
