import Rule30.CopperChimeRun

/-! Drain makes the authenticated phase pattern exact from a threshold onward on one physical execution. In the indexed receiver family this gives a cofinite successful tail. These are different statements. -/
namespace Rule30.Copper.Chime
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
def sender := Quartz.target p
def source := Quartz.seed p w
abbrev launch (i : Nat) := x (sender p) (source p w) i
abbrev device (i : Nat) := socket (sender p) (source p w) i

theorem productive (k : Nat) : live (program (sender p)) (input (source p w)) k := by
  have a := Quartz.running p w k
  have h : tape (sender p) (source p w) (block k)≠[] := by
    rcases stage (sender p) (source p w) k with ⟨e,_⟩|e
    · exact False.elim (a e)
    rw [tape,e]
    change spell (Quartz.Stream p w k)≠[]
    apply mt (congrArg List.length)
    rw [size,List.length_nil]
    have z := mt List.length_eq_zero_iff.mp a
    omega
  exact fun j l => prefixLive _ _ _ h j (by unfold block;omega)

theorem threshold (j : Nat) : Watched.alarm.eventually (launch p w (command j)) ↔
    ∃n<j, Drain.Final p w n := by
  rw [launch,localAlarm]
  exact (Prism.alarm (sender p) (source p w) j).symm.trans (Quartz.threshold p w j)

theorem permanent (j : Nat) : Failed (run (launch p w (command j))) 0 ↔
    ∃ n<j, Drain.Final p w n := by
  rw [launch,watch]
  exact (Prism.alarm (sender p) (source p w) j).symm.trans (Quartz.threshold p w j)

theorem noFalse (h : ¬Prism.Yes p w) (j t : Nat) :
    ¬Watched.alarm.fires (run (launch p w (command j)) t) :=
  by
    intro g
    obtain ⟨u,v⟩ := (Quartz.threshold p w j).mpr ((threshold p w j).mp ⟨t,g⟩)
    exact Quartz.everywhere p w h j u v

theorem tail {n : Nat} (e : Drain.Final p w n) (i k : Nat) :
    aligned ((device p w i).time (input (source p w)) k) ↔
      ∃ j>n, k=command j := by
  rw [device,cadence,Flagged]
  constructor
  · rintro ⟨j,rfl,h⟩
    exact ⟨j,(Quartz.upon p w e j).mp h,rfl⟩
  rintro ⟨j,l,rfl⟩
  exact ⟨j,rfl,(Quartz.upon p w e j).mpr l⟩

theorem accepts (i : Nat) : Report (launch p w i) ↔
    ∃ j, i=command j ∧ ∃n<j, Drain.Final p w n := by
  rw [launch,exactFirst,Flagged]
  exact exists_congr fun j => and_congr_right fun _ =>
    (localAlarm (sender p) (source p w) j).symm.trans (threshold p w j)

theorem cofinite : Prism.Yes p w ↔
    ∃ n, ∀ j≥n, Watched.alarm.eventually (launch p w (command j)) := by
  exact (Quartz.cofinite p w).trans (exists_congr fun j => forall_congr' fun k =>
    forall_congr' fun _ => (Quartz.threshold p w k).trans (threshold p w k).symm)

end Rule30.Copper.Chime
