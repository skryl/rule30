import Rule30.CopperGuardTwoPlan
import Rule30.WatchHeadCanalCode

/-!
A spatial 01 alarm as well as a broken thirteen-tick clock. The first
positive alarm tick is fixed by the width. No time or phase information
is needed to recognize the word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open Queue.Tower.Sentry.Canal

def due (D : Nat) := Copper.raw prog D+(72+129*(Copper.raw prog D+1))

theorem hitAt (x : Row) (j : Int) (t : Nat) :
    Watched.alarm.fires (run (Copper.place x j) t) ↔
      Queue.Tower.Sentry.Canal.hit (run x t) j := by
  rw [atZero]
  simp only [Queue.Tower.Sentry.Canal.hit,Copper.translate,Int.add_zero,Int.zero_add]

theorem alarm (k D : Nat) (v : Word) :
    let b := q.after (q.deck 0 v) D (q.tap k)
    let x := row k D v
    (b=false → Watched.Control.First x (due D)) ∧
    (b=true → ¬Watched.alarm.eventually x) := by
  let T := Copper.raw prog D
  let y := cut k D v
  let d := Copper.arrival prog k D
  have a : Coupler.Panel (run y T) d := (Copper.fit _ _ _).1
  have c := Copper.clean a.1 (Nat.lt_succ_self T)
  have l : run y T (d+31)=q.after (q.deck 0 v) D (q.tap k) := (Copper.fit _ _ _).2
  constructor
  · intro z
    have g := (Copper.announce a c (l.trans z)).1
    exact ⟨(hitAt ..).mpr g.1,fun i h e => g.2 i h ((hitAt ..).mp e)⟩
  rintro z ⟨t,u⟩
  have e := (hitAt ..).mp u
  by_cases b : t<T
  · obtain ⟨_,_,_,p⟩ := c
    exact p t b e
  rw [show t=T+(t-T) by omega,run_add] at e
  exact (a.block (l.trans z)).1 _ _ e

def options (m : Nat) := plan (max 1 m) (by omega)
def span (m : Nat) := max 1 m*(options m).mask.length
def slot (m : Nat) := rank (span m)
def date (m : Nat) := whenAt (max 1 m) (options m)
def payload (w : Word) := Queue.Mask.tape (Queue.Mask.literal w) (options w.length).mask
def source (w : Word) := CTS.initial prog (data (payload w))
def start (w : Word) := row (slot w.length) (date w.length) (data (payload w))

theorem sizePayload (w : Word) : (payload w).length=span w.length := by
  rw [payload,Queue.Mask.size,Queue.Mask.count,span]

theorem present (w : Word) : true∈payload w ↔ true∈w := by
  rw [payload,options,masked _ _ (valid (max 1 w.length) (by omega)).1,Queue.Mask.unchanged]

theorem capture (w : Word) :
    q.after (q.deck 0 (data (payload w))) (date w.length) (q.tap (slot w.length))=vote w := by
  have h := (valid (max 1 w.length) (by omega)).2 _ (Queue.Mask.count w)
  simp only [vote,Queue.Mask.unchanged] at h
  exact h

theorem timing (w : Word) : deadline (payload w).length≤date w.length := by
  rw [sizePayload,date,whenAt,beginAt,span]
  exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem draining (w : Word) : Halts CTS.next CTS.halted (source w) ↔ true∉w := by
  rw [source,stops,present]

theorem alert (w : Word) (g : true∉w) :
    Watched.Control.First (start w) (due (date w.length)) := by
  apply (alarm ..).1
  rw [capture,vote,decide_eq_false g]

theorem quiet (w : Word) (g : true∈w) : ¬Watched.alarm.eventually (start w) := by
  apply (alarm ..).2
  rw [capture,vote,decide_eq_true g]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
