import Rule30.WatchHeadCycleRead
import Rule30.WatchHeadCyclePulse

/-!
Synchronize every live source transition with the actual read of a
Queue word. Exhaustion is an absorbing unmarked state. On input 10
the quiet clause keeps taking live transitions indefinitely.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
open FirstMark (Input tape covers)
open Watched.Control (First)
open CTS (halted)

theorem schedule {k : Input} (h : yes k=true) :
    tape k≠[] ∧ 0<firstDelay k ∧ firstDelay k<stamp k ∧
    Watched.Control.First (start (tape k)) (stamp k) := by
  have g := (pulse k).2
  rw [h] at g
  refine ⟨?_,?_,?_,g⟩ <;> cases k <;> first | contradiction | decide

theorem sounding {k : Input} (h : yes k=true) :
    Watched.alarm.eventually (run (start (tape k)) (firstDelay k)) := by
  obtain ⟨_,_,a,g⟩ := schedule h
  exact ⟨stamp k-firstDelay k,by rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt a)];exact g.1⟩

theorem safe {k : Input} (h : yes k=false) :
    ¬Watched.alarm.eventually (start (tape k)) := by
  have g := (pulse k).2
  rw [h] at g
  exact g

inductive Rel : CTS.Config prog → Row → Prop
  | before (k : Input) (h : yes k=true) :
      Rel (source (tape k) 0) (start (tape k))
  | written (k : Input) (h : yes k=true)
      (a : (boardOf k).State (source (tape k) 1) (firstDelay k)) :
      Rel (source (tape k) 1) (run (start (tape k)) (firstDelay k))
  | quiet (k : Input) (n : Nat) (s : CTS.Config prog) (h : yes k=false)
      (a : (boardOf k).State s n) (v : ¬Halts CTS.next goal.marked s) :
      Rel s (run (start (tape k)) n)
  | drained (s : CTS.Config prog) (x : Row) (a : halted s)
      (v : ¬Watched.alarm.eventually x) : Rel s x

private theorem silent {k : Input} (h : yes k=false) (n : Nat) :
    ¬Watched.alarm.eventually (run (start (tape k)) n) := by
  rintro ⟨m,g⟩
  exact safe h ⟨n+m,by rw [run_add];exact g⟩

private theorem exhausted {s : CTS.Config prog} {x : Row} (a : halted s)
    (v : ¬Watched.alarm.eventually x) :
    Rel (CTS.next s) (run x 1) := by
  have e : CTS.next s=s := by rw [CTS.next,show s.tape=[] from a]
  rw [e]
  apply Rel.drained _ _ a
  rintro ⟨t,g⟩
  exact v ⟨1+t,by rw [run_add];exact g⟩

def simulation : Simulation CTS.next goal.marked Watched.alarm where
  Rel := Rel
  finish := by
    intro s x r m
    cases r with
    | before k _ => exact False.elim (later _ m)
    | written k h _ => exact sounding h
    | quiet _ _ _ _ _ v => exact False.elim (v ⟨0,m⟩)
    | drained s x a _ =>
      have z : s.tape.head?=some true := m.2
      rw [show s.tape=[] from a] at z
      contradiction
  advance := by
    intro s x r m
    cases r with
    | before k h =>
      obtain ⟨e,v,l,z⟩ := schedule h
      exact ⟨firstDelay k,v,.written k h (reading k e),fun j u => z.2 j (Nat.lt_trans u l)⟩
    | written k h _ => exact False.elim (m (second k h))
    | quiet k n s h a v =>
      have q := silent h n
      by_cases e : halted s
      · exact ⟨1,by decide,exhausted e q,fun j _ g => q ⟨j,g⟩⟩
      obtain ⟨t,d⟩ := (moveState a).1.mpr e
      obtain ⟨p,z⟩ := (moveState a).2 t d
      refine ⟨t,p,?_,fun j _ g => q ⟨j,g⟩⟩
      rw [←run_add]
      apply Rel.quiet k _ _ h z
      rintro ⟨i,u⟩
      exact v ⟨i+1,u⟩
    | drained s x a v => exact ⟨1,by decide,exhausted a v,fun j _ g => v ⟨j,g⟩⟩

theorem initial (w : Pulse.Word) (h : w.length≤2) :
    simulation.Rel (CTS.initial prog w) (encode.row w) := by
  obtain ⟨k,rfl⟩ := covers w h
  rw [prepared]
  cases g : yes k with
  | true => exact Rel.before _ g
  | false =>
    apply Rel.quiet k 0 _ g ((boardOf k).start rfl)
    rw [show Halts CTS.next goal.marked (CTS.initial prog (tape k))=marked (tape k) by rfl,
      classification,g]
    decide

theorem correct (w : Pulse.Word) (h : w.length≤2) :
    marked w ↔ Watched.alarm.eventually (encode.row w) :=
  simulation.correct (initial w h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
