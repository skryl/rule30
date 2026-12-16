import Rule30.WatchHeadCanalTwinNorTimingAlarm

/-! Independent edits at a generated pair. One cell selects the
first-empty time, the other enables the alarm. Both are retained
through every generated zero triple on the remaining path. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
open Rule30.CyclicScan
open Meter.Thirteen
open Write (eval)
set_option Elab.async false

def position (n m : Nat) := Write.site (start (count n) m) (boundary n)
def changed (n m : Nat) (a b c d : Bool) (e : Row) :=
  replay (seed n m a b e) (start (count n) m) (boundary n) (d,c)

theorem boundaryPair (n m : Nat) (a b : Bool) (e : Row) :
    let x := seed n m a b e
    Loaded (run x (Write.duration (boundary n))) (position n m) (outlet (count n) m)
      (drain n) (b,a) := by
  have g := mounted (code n) (FIFO.initial a b) e m
  rw [(sizes n).2.2] at g
  have h := Loaded.follow (p:=sender n) (q:=drain n) g
  rw [(sizes n).1,sent] at h
  exact h

theorem editedPair (n m : Nat) (a b c d : Bool) (e : Row) :
    let y := changed n m a b c d e
    Loaded (y (Write.duration (boundary n))) (position n m) (outlet (count n) m) (drain n)
      (d,c) := by
  have g := (restart (sender n) (drain n) (FIFO.initial a b) (d,c) e m).1
  rw [show (sender n++drain n).length=count n from (sizes n).2.2,(sizes n).1] at g
  exact g

theorem edit (n m : Nat) (a b c d : Bool) (e : Row) :
    let y := changed n m a b c d e
    let t := Write.duration (boundary n)
    Shown (y t) (position n m) (d,c) ∧
    FIFO.Trace (y t) (position n m) (pending n c d) (n+1) ∧
    Alarms y n m c d := by
  have g := editedPair n m a b c d e
  have r := restart (sender n) (drain n) (FIFO.initial a b) (d,c) e m
  have u := g.trace (flushed n c d)
  rw [(sizes n).2.1] at u
  rw [show (sender n++drain n).length=count n from (sizes n).2.2,(sizes n).1,drained] at r
  exact ⟨g.visible,u,alarms r.2⟩

theorem delay {x y : Row} {j : Int} {a b : Bool} {n i : Nat}
    (h : Loaded x j y (drain n) (b,a)) (l : i≤n) :
    Shown (run x (Write.duration (i+1))) (Write.site j (i+1)) (!b,!a) := by
  have g : drain n=drain i++FIFO.flush (n-i) := by
    simp only [drain,List.cons_append,FIFO.flush,List.replicate_append_replicate,
      show i+(n-i)=n by omega]
  rw [g] at h
  have w := h.follow.visible
  rw [(sizes i).2.1,drained] at w
  exact w

theorem controls (n m : Nat) (a b : Bool) (e : Row) :
    let early := changed n m a b false true e
    let late := changed n m a b true true e
    (∀c : Bool,∀t,¬Cycle.alarm (changed n m a b c false e) t) ∧
    Cycle.Miss early (date n m false) ∧
    Cycle.Miss late (date n m false+13) := by
  refine ⟨fun c t => ((edit n m a b c false e).2.2.2.2.2 rfl).2 t |>.2,
    ((edit n m a b false true e).2.2.2.2.1 rfl).2.2,?_⟩
  rw [show date n m false+13=date n m true by simp [date,localDate];omega]
  exact ((edit n m a b true true e).2.2.2.2.1 rfl).2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
