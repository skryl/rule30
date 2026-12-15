import Rule30.ForwardLoomRecallWait

/-! Every intermediate frame retains the actual active gate and
its phase, regardless of the controller following the last write. -/
namespace Rule30.ForwardLoom.Recall
open Seam Watched Watched.Control

variable {u : Word} {q : Bool} {n : Nat} (a : Prefix u q n)
include a

theorem holdsValue : Holds (value u) (!q) := by
  obtain ⟨x,e,g⟩ := a.station
  have t := (g []).eq
  rw [seed,machine,original,wired] at t
  have j := (wrote a (tape (script []))).1.eq.symm.trans t
  have v : value u=x := by
    apply Nat.eq_of_testBit_eq
    intro i
    have d := congrFun j (1+↑i)
    rw [machine,cell,Watched.Control.right,Watched.Control.right] at d
    exact d
  rw [v];exact e

theorem arrive (v : Word) (p : Rail) :
    run (writer (u++v) p) (20*u.length)=line (frames v) p (value u) := by
  rw [writer,frames_append,line,append]
  exact (wrote a _).1.eq

theorem arriveBit (v : Word) (p : Rail) :
    ∃y,Holds y q ∧ ∀b,run (writer (u++b::v) p) (readTime u)=
      line (frame b++frames v) p y := by
  obtain ⟨y,e,t⟩ := toggle (holdsValue a)
  rw [Bool.not_not] at e
  have h := t []
  rw [wired,show (4:Nat)=(op 3).length by rfl] at h
  have g := clean h
  have z : Store.feed (op 3) (value u)=y := by
    apply Nat.eq_of_testBit_eq
    intro i
    have d := congrFun ((g.done (tape [])).eq.symm.trans h.eq) (1+↑i)
    rw [cell,Watched.Control.right,Watched.Control.right] at d
    exact d
  refine ⟨y,e,fun b => ?_⟩
  rw [readTime,run_add,arrive a,frames,List.append_assoc,line,append]
  have f := (g.done (pre (frame b++frames v) p)).eq
  rw [z] at f
  exact f

end Rule30.ForwardLoom.Recall
