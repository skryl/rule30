import Rule30.WatchHeadCanalBeatInput

/-! A deadline and an unordered set of request positions.
The circuit has no access to a preselected first request. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)

variable {k n : Nat} {s : List Nat}

theorem raised (n k : Nat) (s : List Nat) : board n s (1+↑k)=true ↔ k∈s := by
  rw [board,if_neg (by omega),show ((1:Int)+↑k-1).toNat=k by omega,decide_eq_true_eq]

theorem blank : Gap.Blank (board n s) k ↔ ∀ t∈s,k≤t := by
  constructor
  · intro z t h
    by_cases a : k≤t
    · exact a
    have u := (raised n t s).mpr h
    rw [z _ (by omega) (by omega)] at u
    contradiction
  intro p i l e
  by_cases g : (i-1).toNat∈s
  · have := p _ g;omega
  rw [board,if_neg (by omega),decide_eq_false g]

theorem first (l : k<n) (a : k∈s) (g : ∀ i∈s,k≤i) : Watched.Control.First (board n s) k :=
  pulse (loaded n s) (blank.mpr g) l ((raised _ _ _).mpr a)

theorem muted (g : ∀ i∈s,n≤i) : ¬Watched.alarm.eventually (board n s) :=
  never (loaded n s) (blank.mpr g)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
