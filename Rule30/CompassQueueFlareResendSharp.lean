import Rule30.CompassQueueFlareResendExample

/-! A common startup transient misses on both rows. Only the high
row gives a second miss and a later catch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Example

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

open Port (Rest doubleLow firstDouble)

def highs (j : Nat) := decide (2≤j ∧ j≠63)

private theorem ordinaryCheck : scan g highs 0 64 (fuel true)=true := by decide +kernel

variable (n : Nat)

theorem runHigh (j : Nat) (e : j≤63) :
    sample (board n true) (site n) j (g j) (highs j) := by
  have u := checked (ready n true) (top n true) ordinaryCheck j (by omega)
  rwa [Nat.zero_add] at u

theorem high :
    firstDouble (board n true) (site n) 63 ∧
    Port.firstPulse (board n true) (site n) 702 ∧
    first (board n true) (733+26*n) ∧
    Column.Heartbeat.breaks (board n true) (732+26*n) := by
  refine nextData (k:=63) (rest n true) ?_ (by decide) (runHigh n 63 (by decide)).2.2 ?_
  · intro i l u
    have p := (runHigh n i (by omega)).2.1.symm.trans u.1
    rw [g,decide_eq_true l] at p;contradiction
  intro i l u p
  have z := (runHigh n i (by omega)).2.2.symm.trans p
  rw [highs,decide_eq_true (by omega)] at z;contradiction

theorem contacts (t : Nat) (l : t≤702) :
    (arrival (run (board n true) t) (site n) ↔ t=9 ∨ t=20 ∨ t=702) ∧
    (Port.pulse (run (board n true) t) (site n) ↔ t=702) := by
  refine ⟨?_,pulse (rest n true) (high n).1 l⟩
  rw [arrived (rest n true) (high n).1 l,(runHigh n (t/11) (by omega)).2.2,
    highs,decide_eq_false_iff_not]
  omega

theorem shielded : ¬rings (run (board n false) 11) := by
  have p : waits Rounds.shut 1 (fuel false)=true := by decide +kernel
  obtain ⟨_,g,u,v,_⟩ := Rounds.through (ready n false) (top n false) p
  exact Rounds.silent u v g

theorem quiet : ¬rings (board n false) := by
  rintro ⟨t,s⟩
  by_cases l : t<11
  · exact (Armed.prefix (ready n false) t (by omega)).1.quiet
      (by unfold site;omega) (by unfold site;omega) s
  apply shielded n
  exact ⟨t-11,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact s⟩

theorem sameFirst :
    arrival (run (board n false) 9) (site n) ∧
    ¬Port.pulse (run (board n false) 9) (site n) := by
  have p : scan (fun _ => true) (fun _ => false) 0 1 (fuel false)=true := by decide +kernel
  have q := (checked (ready n false) (top n false) p 0 (by decide)).2.2
  exact ⟨⟨((rest n false).phase (t:=9) (fun i l => by omega)).mpr (by decide),q⟩,
    fun r => quiet n ((rest n false).alarm.mpr ⟨9,r⟩)⟩

theorem alarm (b : Bool) (i : Nat) :
    (clock n b).RawReport [1] 0 i 0 ↔ Column.detects (board n b) := by
  rw [report,Column.equivalence (ready n b)]
  cases b
  · exact iff_of_false (by decide) (quiet n)
  exact iff_of_true rfl (high n).2.2.1.rings

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Example
