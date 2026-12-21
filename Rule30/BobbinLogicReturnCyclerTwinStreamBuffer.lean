import Rule30.BobbinLogicReturnCyclerTwinStreamRelease

/-! Interior copies of a stream restore all the entering phases.
Only the final copy must return the rotated history to the queue.
This lets many identical banks calculate with the same input bits. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends flat)
set_option Elab.async false

def path (w : Word) := w.flatMap phases
def shifted (w : Word) := w.flatMap fun b => (phases b).tail++[0]

def bridge (b : Bool) := Drift.convert (flat 5) (phases b) []

def delay (e : Tape) : Nat → Word → Tape
  | n,[] => Drift.deposit n e
  | n,b::w => Drift.deposit n (firstField b)++delay e (n+5) w++Drift.deposit n (bridge b)

def buffer (e : Tape) : Nat → Word → Word
  | n,[] => Energy.literal 0 (Drift.deposit n e)
  | n,b::w => pin n firstField b++buffer e (n+5) w++pin n bridge b

theorem length (w : Word) : (path w).length=5*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [path,List.flatMap_cons,List.length_append,←path,ih,List.length_cons,
      show (phases b).length=5 by cases b <;> rfl]
    omega

theorem wrap (w : Word) : 0::shifted w=path w++[0] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [shifted,List.flatMap_cons,←shifted,List.append_assoc,List.singleton_append,
      ih,show path (b::w)=phases b++path w from rfl,List.append_assoc]
    cases b <;> rfl

theorem banks (v w : Word) : Sends (path w) (bank v) (path w) (bank (run v w)) := by
  induction w generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih => exact (update b v).thenRun (ih _)

theorem close {e t : Tape} {w : Word} (h : Ready e w t) :
    Sends (path w) t (shifted w) e := by
  induction w generalizing t with
  | nil =>
    rw [Ready] at h
    exact ⟨rfl,h⟩
  | cons b w ih =>
    obtain ⟨u,j,i⟩ := h
    exact j.thenRun (ih i)

theorem readBuffer (e : Tape) (n : Nat) (w : Word) :
    scan 0 (buffer e n w)=⟨0,delay e n w⟩ := by
  induction w generalizing n with
  | nil => exact Energy.install _ _
  | cons b w ih => exact joinScan (joinScan (pinScan _ _ _) (ih _)) (pinScan _ _ _)

theorem waiting (e : Tape) (n : Nat) (w : Word) :
    Sends (flat n++path w) (delay e n w) (flat n++path w) e := by
  induction w generalizing n with
  | nil =>
    rw [show path []=[] from rfl,List.append_nil]
    exact Drift.deposit_ok _ _
  | cons b w ih =>
    have j : Sends (flat 5) (bridge b) (phases b) [] :=
      Drift.realizes _ _ _ (by cases b <;> rfl)
    have l := ((Drift.Sends.thenRun (Drift.deposit_ok n _) (firstFieldOK b)).thenRun
      (Sends.empty (path w)))
    have r := ((Drift.Sends.thenRun (Drift.deposit_ok n _) j).thenRun (Sends.empty (path w)))
    have k := ih (n+5)
    rw [flat.add] at k
    have a := (l.join k).join r
    rw [List.nil_append,List.append_nil,List.append_assoc] at a
    exact a

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
