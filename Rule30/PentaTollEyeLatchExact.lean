import Rule30.PentaTollEyeLatchBoard
import Rule30.PentaTollEyeLatchTable

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

def test : Bool → Bool → Record
  | false,false => case0
  | false,true => case1
  | true,false => case2
  | true,true => case3

theorem starts (q b : Bool) : (test q b).start=wire (word q b) := by
  cases q <;> cases b
  · exact start0Eq
  · exact start1Eq
  · exact start2Eq
  · exact start3Eq

theorem trials (q b : Bool) : Runs (test q b) ∧ receipt (test q b) q b := by
  cases q <;> cases b
  · exact ⟨case0Valid,case0Check⟩
  · exact ⟨case1Valid,case1Check⟩
  · exact ⟨case2Valid,case2Check⟩
  · exact ⟨case3Valid,case3Check⟩

theorem actual (q b : Bool) : Path (board q b) (test q b) :=
  paths (by rw [starts];exact packed q b) (trials q b).1

theorem verified (q b : Bool) : Signals (board q b) q b :=
  inspect (actual q b) (trials q b).2

/-- Arbitrary changes beyond the finite initial cone cannot affect
the observations, even for the single edited comparison. -/
theorem allTails {x : Row} {q b : Bool} (s : Region x (wire (word q b))) :
    Signals x q b := by
  have r := trials q b
  rw [←starts] at s
  exact inspect (paths s r.1) r.2


end Rule30.Penta.Toll.EyeLatch
