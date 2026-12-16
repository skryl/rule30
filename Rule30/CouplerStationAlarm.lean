import Rule30.CouplerStationReturn
import Rule30.CanalAncestryAlarm

/-! An input arriving at any time after a quiet prefix. The two
vertical alarms require neither a timer nor a phase comparison. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open QueueVeto.Contact
open Ancestry
namespace Station

variable {x : Row} {b : Int} {p t : Nat}

theorem Ready.late (u : Ready (run x t) b) (q : Quiet x b t)
    (e : run x t (b+41)=false) : First x b (t+104) := by
  have f := u.send e
  refine ⟨?_,?_⟩
  · rw [run_add]
    exact f.1
  intro i hi
  by_cases a : i<t
  · exact q i a
  rw [show i=t+(i-t) by omega,run_add]
  exact f.2 _ (by omega)

theorem Ready.alarm (u : Ready (run x t) b) (q : Quiet x b t)
    (h : Lower x b p) (e : run x t (b+41)=false) :
    Onset (three x b) (t+105) ∧ Onset (two x b) (t+118) :=
  direct h (u.late q e) (by omega)

theorem Ready.silent (u : Ready (run x t) b) (q : Quiet x b t)
    (h : Lower x b p) (e : run x t (b+41)=true) (i : Nat) :
    ¬two x b i ∧ ¬three x b i := by
  apply QueueVeto.Contact.quiet h
  intro j
  by_cases a : j<t
  · exact q j a
  rw [show j=t+(j-t) by omega,run_add]
  simpa using (u.block e).1 0 (j-t)

end Station
end Rule30.Coupler
