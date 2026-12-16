import Rule30.MovingLinkReloadClock

/-! The same selector also forces a mismatch at its own station.
A putative later reload must be separated from earlier clock
monitoring. -/
namespace Rule30.MovingLink.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rewind
open Repetition (Failed)

variable {x : Row} {e : Int} {a b : Bool} {n : Nat}

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

private theorem ahead (h : Loaded x e 53 (word a b)) : trace x e 3 9 := by
  have g : inspect (fun _ _ => true) 9 3 (word a b)=true := by
    cases a <;> cases b <;> decide
  exact h.clean (by decide) (inspected g e).1

theorem hereLate (h : Loaded (run x 7) e 53 (word false b)) :
    x e=false ∧ run x 13 e=true := by
  have g : cert false 53 (word false b) [50,43,37,33,28,18]=true := by
    cases b <;> decide +kernel
  refine ⟨forced g h.2,?_⟩
  rw [show 13=7+6 by decide,run_add,((ahead h).1 6 (by decide)).1.current]
  decide

theorem hereEarly (h : Loaded (run x 4) e 53 (word true b)) :
    x e=false ∧ run x 13 e=true := by
  have g : cert false 38 (word true b) [35,29,22]=true := by
    cases b <;> decide +kernel
  refine ⟨forced g (h.take (by decide) (by cases b <;> decide +kernel)).2,?_⟩
  rw [show 13=4+9 by decide,run_add,(ahead h).2.current]
  decide

theorem failsHere (h : Loaded (run x n) e 53 (word a b)) (l : 7≤n) :
    Failed (run x) e := by
  cases a
  · rw [←Nat.sub_add_cancel l,run_add] at h
    obtain ⟨u,v⟩ := hereLate h
    refine ⟨n-7,?_⟩
    rw [run_add,v,u]
    decide
  rw [←Nat.sub_add_cancel (show 4≤n by omega),run_add] at h
  obtain ⟨u,v⟩ := hereEarly h
  refine ⟨n-4,?_⟩
  rw [run_add,v,u]
  decide

end Rule30.MovingLink.Relay
