import Rule30.QueueDialTriClock

/-! The same receiver at zero watches continuously from tick zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
open Tower.Sentry.Canal
open Vote (Bits)
open Watched.Control.Seven.Edge.Sound
open Port.Vertical (three)

def pairDate (v : Bits) := date v+(156+129*count)
def alarm (v : Bits) := pairDate v+1

variable (v : Bits)

theorem dispatch (q : v.result=true) :
    Watched.Control.First (initial v) (pairDate v) := by
  have h := receive v q (count)
  rw [show d-41*↑(count)=0 by unfold d;omega] at h
  refine ⟨(atZero _).mpr (by rw [pairDate,run_add,arrive v];exact h.1),?_⟩
  intro i hi
  by_cases e : i≤date v
  · exact earlier v _ e
  rw [show i=date v+(i-date v) by omega,run_add,arrive v,atZero]
  exact h.2 _ (by unfold pairDate at hi;omega)

theorem never (q : v.result=false) : ¬Watched.alarm.eventually (initial v) := by
  rintro ⟨i,h⟩
  by_cases e : i≤date v
  · exact earlier v _ e h
  rw [show i=date v+(i-date v) by omega,run_add,arrive v,atZero] at h
  have f := blocked v q (count) (i-date v)
  rw [show d-41*↑(count)=0 by unfold d;omega] at f
  exact f h

theorem yes (q : v.result=true) :
    Port.Vertical.first (three (initial v)) (alarm v) := by
  have e : pairDate v%13=11 := by unfold pairDate count horizon date;omega
  have f := failure (west v) (dispatch v q) e (by unfold pairDate;omega)
  exact (Port.Vertical.missing f (by omega)).1

theorem no (q : v.result=false) (i : Nat) : ¬three (initial v) i :=
  (Port.Vertical.quietColumn
    (Watched.Control.Seven.Edge.Sound.quiet (west v) (never v q)) i).1

theorem reports : Crossing.read (initial v) ↔ v.result=true := by
  cases q : v.result with
  | false => exact iff_of_false (fun ⟨i,h⟩ => no v q i h) (by decide)
  | true => exact iff_of_true ⟨_,(yes v q).1⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
