import Rule30.WatchHeadCanalNearCode

/-! The two-counter clock and three fixed cells on the shortened
row detect the generated mark of the same unedited Queue orbit. -/
namespace Rule30.SparseTag.Tide.Near
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost breaks pulse)
open Cable.Oscillator (count calibrated)
open Two.Feedback.Five.Watch
set_option maxRecDepth 4500
open Beat (tempo)
open Fast (shape)

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem trace : Beat.Trace Window.alarm (raw xs n b) (clock B xs n b a) := by
  have r := (ready B xs n b a).1
  have h := Beat.trace B xs n b a
  refine ⟨loaded ..,h.entry,h.phase,h.steady,?_,?_⟩
  · intro i l
    rw [actual]
    rw [length] at l
    have := Beat.monotone a
    exact r.quiet _ (by unfold Window.date Window.lag tempo;omega)
  rw [actual,r.ever,source]

theorem initialized :
    (Beat.simulation Window.alarm).Rel (CTS.initial program (raw xs n b))
      ((code B).row (raw xs n b)) := by
  rw [encoded B xs n b a,←actual B xs n b a]
  exact (trace B xs n b a).initial

theorem onTime (t : Nat) :
    breaks ((code B).row (raw xs n b)) t ↔ b=true ∧ t=due (tempo B) := by
  rw [encoded B xs n b a]
  exact (ready B xs n b a).2.first t

theorem undisturbed (t : Nat) :
    run ((code B).row (raw xs n false)) t 2=pulse t := by
  rw [encoded B xs n false a,(ready B xs n false a).2.quiet rfl,
    Column.Heartbeat.pattern]
  simp

theorem receiver :
    let x := (code B).row (raw xs n b)
    ((∃t,lost x t) ↔ Reaches (CTS.initial program (raw xs n b))) ∧
    ((∃t,lost x t) ↔ Window.alarm.eventually x) ∧
    ((∃t,lost x t) ↔ ∃i,(clock B xs n b a).RawReport (shape program) 3 i 0) := by
  dsimp only
  rw [encoded B xs n b a,Column.Heartbeat.local_test (Window.armed (enabled B xs n b a)),
    (ready B xs n b a).1.hears,(ready B xs n b a).1.ever]
  have h := (clock B xs n b a).rawObserver
    (p:=target) (w:=raw xs n b) (loaded B xs n b a) (trace B xs n b a).entry
  exact ⟨(source xs n b).symm,Iff.rfl,(source xs n b).symm.trans h⟩

theorem inverse (t : Nat) (e : breaks ((code B).row (raw xs n b)) t) :
    b=true ∧ Window.recover t+14=tempo B := by
  refine ⟨((onTime B xs n b a t).mp e).1,?_⟩
  rw [encoded B xs n b a] at e
  have z := (window xs n).1
  have u := Beat.clearance B xs n a
  exact decode (Beat.synced B xs n b a) (by omega) e

end Rule30.SparseTag.Tide.Near
