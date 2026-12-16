import Rule30.DoubleRelayBobbinTrackLatchDuoShutterPlan
import Rule30.DoubleRelayBobbinTrackLatchDuoShutterGap
import Rule30.DoubleRelayBobbinTrackLatchEdgeScript

/-! Exact first-break tests on a family of single-use installations.
The two raw samples have fixed command separation fourteen. Every
installation has the same west period and a blank eastern exterior. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

variable {P v : Word} {H : Prop} (h : Emitter P v H)
    (s : ¬H → Edge.Last P v) (i : Nat)
local notation "X" => board P v i
local notation "A" => approach P v i
local notation "T" => time P v i
local notation "U" => samples P v true i
local notation "B" => samples P v true (i+14)

include h

theorem exteriors :
    (∀j<13,X j=bit (38+j)) ∧
    (∀j>move P v i+↑(TrackOrigin.tag (program P) (tape v)).length+1,X j=false) := by
  have q := (aligned P v i).exterior (contact i h) (Nat.zero_le _)
  constructor
  · intro j l
    rw [show X j=bit (51+39*↑(0:Nat)+(j-13)) from q j l]
    exact same (by omega)
  intro j l
  have a := literal P v i (j-move P v i) (by omega)
  rw [Int.sub_add_cancel,East.row,TrackOrigin.literalRow] at a
  exact a.trans (TrackOrigin.tail _ _ _ (by omega))

theorem mode :
    run X T (A-2)=(!prior P v i X) ∧
    run X T A=B ∧
    run X (T+2) (A-2)=(!(U && B)) ∧ run X (T+2) (A-1)=(U && B) := by
  have g := contact i h
  rw [readback,approval,run_add]
  exact ⟨g.raw.1,g.raw.2,g.result⟩

theorem supplied :
    Verdict X (output P v i) (U && B) ∧
    Verdict (Quiet.Beam.veto X T A) (due 0 A) (U && !B) ∧
    Verdict (Quiet.Beam.veto X T (A-2)) (due 0 A) (!U && B) := by
  rw [←end_time]
  exact interventions (aligned P v i) (contact i h)

theorem first_break (t : Nat) :
    Column.Heartbeat.breaks X t ↔ U=true ∧ B=true ∧ t=output P v i := by
  rw [(supplied h i).1.2.2.1,Bool.and_eq_true,and_assoc]

theorem veto (t : Nat) (g : Column.Heartbeat.breaks X t) :
    Column.Heartbeat.intact (Quiet.Beam.veto X T A) ∧
    Column.Heartbeat.intact (Quiet.Beam.veto X T (A-2)) := by
  obtain ⟨u,b,_⟩ := (first_break h i t).mp g
  obtain ⟨_,r,z⟩ := supplied h i
  rw [u,b] at r z
  exact ⟨r.2.1.mpr rfl,z.2.1.mpr rfl⟩

include s

theorem quiet (no : ¬H) : Column.Heartbeat.intact X := by
  rw [(supplied h i).1.2.1]
  apply Bool.eq_false_iff.mpr
  intro g
  rw [Bool.and_eq_true] at g
  exact no (sound h s g.1 g.2)

theorem complete (cut : Nat) :
    (∃n,cut≤n ∧ ∃t,cut≤t ∧ Column.Heartbeat.breaks (board P v n) t) ↔ H := by
  constructor
  · rintro ⟨n,_,t,_,g⟩
    obtain ⟨x,y,_⟩ := (first_break h n t).mp g
    exact sound h s x y
  intro u
  obtain ⟨n,l,f,b⟩ := (repeatable h s cut).mpr u
  have e (k : Nat) : k≤East.tick P v k := by
    induction k with
    | zero => omega
    | succ k ih => exact Nat.lt_of_le_of_lt ih (East.rising h (Nat.lt_succ_self k))
  refine ⟨n,l,output P v n,?_,(first_break h n _).mpr ⟨f,b,rfl⟩⟩
  have := e (n+14)
  unfold output receipt time
  omega

theorem anytime (cut : Nat) :
    (∃n,cut≤n ∧ Column.detects (board P v n)) ↔ H := by
  constructor
  · rintro ⟨n,_,g⟩
    rw [(supplied h n).1.1,Bool.and_eq_true] at g
    exact sound h s g.1 g.2
  intro u
  obtain ⟨n,l,f,b⟩ := (repeatable h s cut).mpr u
  exact ⟨n,l,(supplied h n).1.1.mpr ((Bool.and_eq_true ..).mpr ⟨f,b⟩)⟩

omit h s
namespace Script
open Edge.Script (word correct last)
variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n))

theorem inspect (cut : Nat) :
    (∃i,cut≤i ∧ ∃t,cut≤t ∧ Column.Heartbeat.breaks (board Edge.Script.P (word q z) i) t) ↔
      Halts (Two.step q) (Two.stopped q) z := complete (correct q z) (last q z) cut

theorem detects (cut : Nat) :
    (∃i,cut≤i ∧ Column.detects (board Edge.Script.P (word q z) i)) ↔ Halts (Two.step q) (Two.stopped q) z :=
  anytime (correct q z) (last q z) cut

end Script
end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
