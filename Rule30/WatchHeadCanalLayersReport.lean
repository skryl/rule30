import Rule30.WatchHeadCanalLayersAlarm

/-! The passive movement report and the stationary event coincide.
Every earlier visit is an actual negative report on the same row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity.Layers
open Compass.Pulse (Word)
variable (n d : Nat) (w : Word)

def report (n : Nat) (v : Word) (k : Nat) :=
  (reader n v).Report prog.size (Queue.data prog).length goal.mark.val k 0

theorem observed (v : Word) (k : Nat) :
    report n v k ↔ goal.marked (iterateSource CTS.next (initial v) k) :=
  ((reader n v).markedStep (p:=goal) (table n v) ((reader n v).start rfl) k).symm

theorem qualified :
    let v := stack d (tape w)
    (∀ i<count v, ¬report n v i) ∧
    (report n v (count v) ↔ parity w=true) ∧
    (Watched.alarm.eventually ((code n).row v) ↔ ∃ m, report n v m) := by
  intro v
  refine ⟨fun i l e => (history d w).2.1 i l ((observed n v i).mp e),
    (observed n v _).trans (now d w),?_⟩
  exact (exact n d w).trans ((reader n v).observer (p:=goal) (table n v) rfl)

theorem unbounded (k : Nat) :
    ∃ v, k≤tally (initial v) (count v-1) ∧ k<count v ∧
      Scan.Path prog (reader n v) 0 (count v) (ticks v) ∧
      (∀ i<count v, ¬report n v i) ∧ (report n v (count v) ↔ parity w=true) ∧
      (Watched.alarm.eventually ((code n).row v) ↔ parity w=true) := by
  have a := long k w
  have b : k≤k*(tape w).length :=
    Nat.le_mul_of_pos_right _ (by rw [Parity.width];omega)
  have q := qualified n k w
  exact ⟨stack k (tape w),by rw [(before k w).2.2];omega,by omega,real n k w,q.1,q.2.1,
    (exact n k w).trans (source k w)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity.Layers
