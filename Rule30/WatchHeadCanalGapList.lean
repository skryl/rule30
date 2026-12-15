import Rule30.WatchHeadCanalGapCode

/-! The requests can be supplied in any order, with duplicates.
The first report is selected by the orbit alone. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
open Watched.Control (Rail pairs shove)

variable {k n : Nat} {s : List Nat}

theorem empty : Blank (board n s) k ↔ ∀ t∈s,k≤t := by
  constructor
  · intro z t h
    by_cases a : k≤t
    · exact a
    have u := (bitAt n t s).mpr h
    rw [z _ (by omega) (by omega)] at u
    contradiction
  intro p i l e
  by_cases g : (i-1).toNat∈s
  · have := p _ g;omega
  rw [board,if_neg (by omega),decide_eq_false g]

theorem earliest :
    Watched.Control.First (board n s) k ↔ k<n ∧ (∀ t∈s,k≤t) ∧ k∈s := by
  rw [first (loaded n s),empty,bitAt]

theorem report :
    Watched.alarm.eventually (board n s) ↔ ∃ t∈s,t<n := by
  rw [answer (loaded n s),empty]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Gap
