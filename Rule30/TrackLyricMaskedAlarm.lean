import Rule30.TrackLyricMasked

/-! All possible starts on the masked preliminary circuit, including
the prelude and slot boundaries. The spatial plate and fixed-site test
admit arbitrary eastern finite data. The one-bit path uses a blank east. -/
namespace Rule30.TrackLyric.Masked
open Penta.Toll.East.StrikeGrid
open Penta.Toll.East.StrikeGrid.Fifo
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 700

variable (f : Mask) (p u : List Bool)

def dates (p : List Bool) (lag t : Nat) := ∃d,t=524288*(p.length+d)+lag

theorem events (lag t : Nat) :
    (∃k,t=524288*k+lag ∧ report f p k=true) ↔ flag f p p.length=true ∧ dates p lag t := by
  simp only [report,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨k,e,l,h⟩
    exact ⟨h,k-p.length,by omega⟩
  rintro ⟨h,d,e⟩
  exact ⟨p.length+d,e,by omega,h⟩

theorem pulse (t : Nat) :
    Sparse.probe ((install f p).row u) t ↔ ∃k,t=524288*k+70515 ∧ report f p k=true := by
  have w : Window.Tracks ((install f p).row u) (report f p) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed f p u) k)).window
  have z : Sparse.Tracks ((install f p).row u) (report f p) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed f p u) k)).sparse
  rw [Sparse.equivalent z w,Window.equivalent w,Window.allTicks w]

theorem plate (t : Nat) :
    Plate.alarm.fires (run ((install f p).row u) t) ↔ flag f p p.length=true ∧ dates p 69537 t := by
  rw [←events]
  refine Plate.exactTimes (pulse f p u) ?_ t
  intro k e
  have a := runs (seed f p u) k
  rw [run_add,run_add]
  refine ⟨?_,(slot a).contact.trans e⟩
  have v : Held (run ((install f p).row u) (524288*k))
      (Positive.load (plan f p k) (supply f p (k+1))) (state f p k) :=
    ⟨a.base.trans (Positive.controller.assembled (plan f p) k),a.data⟩
  rw [report,Bool.and_eq_true,decide_eq_true_eq] at e
  rw [plan,if_neg (by omega),Positive.load,state,dif_neg (by omega)] at v
  exact Plate.regular v

theorem oneSite (t : Nat) :
    Sparse.probe ((install f p).row u) t ↔ flag f p p.length=true ∧ dates p 70515 t :=
  (pulse f p u t).trans (events f p 70515 t)

theorem oneBit (t : Nat) :
    run ((install f p).row []) t (Leap.site t)=true ↔ flag f p p.length=true ∧ dates p 69556 t := by
  have z : Leap.clear ((install f p).row []) 8 := by
    intro j r
    rw [east _ _ _ _ r];simp
  rw [Leap.pin z,←events]
  apply exists_congr
  intro k
  rw [(slot (runs (seed f p []) k)).contact]

end Rule30.TrackLyric.Masked
