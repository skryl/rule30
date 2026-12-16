import Rule30.QueueDialChoirResult
import Rule30.TrackVoltageCounter
import Rule30.CopperGuardDuetSource

/-! Generate every possible initial tape for a Track warning by reversing the fixed eight appendants. The actual input is never inspected by the generator. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice slide slideRun)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary
open Watched.Control.Motion.Duet.Sync (ticks)
open Copper.GuardDuet (plate core span)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open HiddenTile.Ivy.Fifo (line takeOne tick)
local notation "program" => TrackSignal.table
set_option maxRecDepth 12000
set_option maxHeartbeats 90000


def undo (a v : Word) : List Word :=
  let r := v.take (v.length-a.length)
  (false::v)::(if r++a=v then [true::r] else [])
def parents (p : CTS.Program) : Nat → Word → List Word
  | 0,v => [v]
  | j+1,v => (undo (HiddenTile.Ivy.Fifo.table p j) v).flatMap (parents p j)
def targets (P : Word) : Nat → List Word
  | 0 => [ten]
  | h+1 => targets P h ++ parents (program P) (h+1) ten

theorem nonempty {a v w : Word} (g : w∈undo a v) : w≠[] := by
  rw [undo] at g
  split at g <;> simp at g <;> first | subst w;simp | rcases g with rfl|rfl <;> simp

theorem previous (a w v : Word) (l : v≠[]) : w∈undo a v ↔ takeOne a w=v := by
  cases w with
  | nil => exact iff_of_false (fun g => nonempty g rfl) (Ne.symm l)
  | cons b w =>
    cases b
    · rw [undo]
      split <;> simp [takeOne]
    constructor
    · intro g
      rw [undo] at g
      split at g <;> rename_i e <;> simp at g
      rw [takeOne,if_pos rfl,g,e]
    intro h
    change w++a=v at h
    subst v
    rw [undo,List.length_append,Nat.add_sub_cancel,List.take_left,if_pos rfl]
    simp

theorem generated (p : CTS.Program) (j : Nat) (w v : Word) (l : v≠[]) :
    w∈parents p j v ↔ HiddenTile.Ivy.Fifo.line p w j=v := by
  induction j generalizing v with
  | zero => exact List.mem_singleton
  | succ j ih =>
    rw [parents,List.mem_flatMap,HiddenTile.Ivy.Fifo.tick]
    constructor
    · rintro ⟨y,g,q⟩
      rw [(ih _ (nonempty g)).mp q]
      exact (previous _ _ _ l).mp g
    intro e
    have g := (previous _ _ _ l).mpr e
    exact ⟨_,g,(ih _ (nonempty g)).mpr rfl⟩

theorem catalog (P w : Word) (h : Nat) :
    w∈targets P h ↔ ∃j,j≤h ∧ HiddenTile.Ivy.Fifo.line (program P) w j=ten := by
  induction h with
  | zero =>
    rw [targets,List.mem_singleton]
    exact ⟨fun e => ⟨0,Nat.le_refl _,e⟩,by rintro ⟨j,b,c⟩;rw [show j=0 by omega] at c;exact c⟩
  | succ h ih =>
    rw [targets,List.mem_append,ih,generated _ _ _ _ (by decide)]
    constructor
    · rintro (⟨j,b,c⟩|e)
      · exact ⟨j,by omega,c⟩
      exact ⟨_,Nat.le_refl _,e⟩
    rintro ⟨j,b,c⟩
    rcases Nat.eq_or_lt_of_le b with rfl|e
    · exact .inr c
    exact .inl ⟨_,by omega,c⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quota
