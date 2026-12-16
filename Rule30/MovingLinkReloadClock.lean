import Rule30.MovingLinkReload
import Rule30.MovingLinkClock

/-! A 53-tick repair can reproduce the marker. It cannot place
the same full two-control prefix at the new station. -/
namespace Rule30.MovingLink.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Repetition (Failed)

variable {x : Row} {d e : Int} {a b : Bool} {n : Nat}

theorem breaks (h : Loaded (run x n) e 53 (word a b)) (l : 12≤n) :
    Failed (run x) (e-41) := by
  cases a
  · rw [←Nat.sub_add_cancel l,run_add] at h
    obtain ⟨u,v⟩ := oldLate h
    refine ⟨n-12,?_⟩
    rw [run_add,v,u]
    decide
  rw [←Nat.sub_add_cancel (show 10≤n by omega),run_add] at h
  obtain ⟨u,v⟩ := oldEarly h
  refine ⟨n-10,?_⟩
  rw [run_add,v,u]
  decide

theorem noReload (t : trace x d 3 53) (a b : Bool) :
    ¬Loaded (run x 53) (d+41) 53 (word a b) := by
  intro h
  cases a
  · rw [show 53=41+12 by decide,run_add] at h
    have w := (oldLate h).1
    rw [show d+41-41=d by omega,((t.1 41 (by decide)).1.current)] at w
    exact absurd w (by decide)
  rw [show 53=43+10 by decide,run_add] at h
  have w := (oldEarly h).1
  rw [show d+41-41=d by omega,((t.1 43 (by decide)).1.current)] at w
  exact absurd w (by decide)

theorem noLoop (h : Loaded x d 239 (word false b)) (u v : Bool) :
    ¬Loaded (run x 53) (d+41) 115 (word u v) :=
  fun q => noReload (handoff h).1 u v (q.take (by decide) (by
    cases u <;> cases v <;> decide +kernel))

end Rule30.MovingLink.Relay
