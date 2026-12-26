import Rule30.BobbinLogicTailTrioPort

/-! Local timed release. Any chosen word of labels can wait through
either live phase history, then be decoded after a local phase change.
The words that cause and undo that change do not depend on the payload. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
open Drift (Sends)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

def index (b : Bool) : Site := if b then 1 else 0

theorem admissible (b : Bool) : index b ≠ 2 := by cases b <;> decide

def mode (b : Bool) := quiet (index b) 46
def unlock := rest 45 ++ [2,0]
def release (b : Bool) := history (index b) ++ unlock

/-- The extra inversion makes a true bit emit a 2 and a false bit
emit a 3 at phase two. The last sweep then uses ordinary steering. -/
def symbols (w : Word) := (w.map (!·)).map code
def pack (u : Tape) := symbols (steer 0 0 u)

theorem prewrite (w : Word) : Sends [2] (symbols w) [2] (middle w) := by
  induction w with
  | nil => exact Sends.empty _
  | cons b w ih =>
    have a : Sends [2] (symbols [b]) [2] (middle [b]) := by
      cases b <;> exact ⟨rfl,rfl⟩
    exact a.join ih

theorem parked (b : Bool) (u : Tape) : Sends (mode b) (pack u) (mode b) (pack u) :=
  bank (index b) 46 _

theorem decode (b : Bool) (u : Tape) : Sends (release b) (pack u) (release b) u := by
  have p := bank (index b) 45 ((steer 0 0 u).map (!·))
  have q := (prewrite (steer 0 0 u)).thenRun (Sends.row (Exact.unlock 0 ⟨0,u⟩))
  rw [release,unlock,←List.append_assoc]
  exact p.thenRun q

def lift (u : Tape) := rightLink ++ select (fun _ => u) ++ leftLink

theorem lifted (b : Bool) (u : Tape) :
    Sends (history (index b)) (lift u) (history (index b)) u := by
  obtain ⟨x,y⟩ := connect _ (admissible b)
  have h := (y.join (choose (index b) (fun _ => u))).join x
  rw [List.nil_append,List.append_nil] at h
  exact h

def start := lift (Drift.convert (rest 46) unlock [])
def stop := lift (Drift.convert unlock (rest 46) [])

theorem opening (b : Bool) : Sends (mode b) start (release b) [] :=
  (lifted b _).thenRun (Drift.realizes (rest 46) unlock [] (by decide +kernel))

theorem closing (b : Bool) : Sends (release b) stop (mode b) [] :=
  (lifted b _).thenRun (Drift.realizes unlock (rest 46) [] (by decide +kernel))

theorem emit (b : Bool) (u : Tape) :
    Sends (mode b) (start ++ pack u ++ stop) (mode b) u := by
  have h := ((opening b).join (decode b u)).join (closing b)
  rw [List.nil_append,List.append_nil] at h
  exact h

theorem packSize (u : Tape) : (pack u).length ≤ 5*u.length+4 := by
  rw [pack,symbols,List.length_map,List.length_map]
  exact Fifo.cost _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold
