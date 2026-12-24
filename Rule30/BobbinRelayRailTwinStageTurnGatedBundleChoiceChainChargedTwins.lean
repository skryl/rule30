import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedLoop

/-!
One physical payment change gives opposite termination outcomes, with
fixed initial data and the same detector and marker motions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

open Flow.Paths (Point)

/-- Explicit second visits. Changing just the payment moves
the event and has opposite effects on the alarm and on termination. -/
theorem opposite :
    let x := twin 0
    let y := twin 1
    route x 4 2 (987360,1448928) ∧ route y 4 2 (1974585,2897856) ∧
    ¬alarm (Flow.Relay.move x (987360,1448928)) 4 ∧
    alarm (Flow.Relay.move y (1974585,2897856)) 4 ∧
    ¬detects x 4 2 ∧ detects y 4 2 := by
  have h := small (i:=0) (by decide)
  have g := small (i:=1) (by decide)
  have f : Live (twin 0) (pair 0) 4 0 := seed ..
  have v : Live (twin 1) (pair 1) 4 0 := seed ..
  have r : route (twin 0) 4 2 (987360,1448928) := (landing h f).mpr (by decide)
  have s : route (twin 1) 4 2 (1974585,2897856) := (landing g v).mpr (by decide)
  have z : ¬(pair 0).done 0 := by unfold Machine.done;decide
  have q : (pair 1).done ((pair 1).next 0) := by unfold Machine.done;decide
  have e : (pair 0).next 0=0 := by decide
  have u (n : Nat) : iterateSource (pair 0).next 0 n=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterateSource,e,ih]
  refine ⟨r,s,?_,(nextAlarm g v s).mpr q,?_,(exact g v).mpr ⟨1,q⟩⟩
  · intro l
    exact z ((nextAlarm h f r).mp l)
  intro t
  obtain ⟨n,b⟩ := (exact h f).mp t
  rw [u] at b
  exact z b

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
