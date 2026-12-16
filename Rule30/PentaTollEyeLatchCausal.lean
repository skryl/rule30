import Rule30.PentaTollEyeLatchEncoding
import Rule30.PentaTollEyeLatchTurned3

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Rule30.Routing.Op (LeftEq)
open Rule30.Diagonal.Packets.Spatial (cone)
set_option maxRecDepth 5000
variable {x y : Row} {q b : Bool}

theorem recovers (q b : Bool) : Recovered q b := by
  cases q <;> cases b
  · exact turned0
  · exact turned1
  · exact turned2
  exact turned3

/-- Diagnostic only. Restart the film at the first pickup, inverting
one site. The same detector now gives the complementary answer. -/
theorem counterfactual (q b : Bool) :
    ((∃t,double (edit (encoding.row [q,b])) t) ↔ (q ^^ b)=false) ∧
    ((∀m,∃t,m≤t ∧ double (edit (encoding.row [q,b])) t) ↔ (q ^^ b)=false) := by
  rw [encoded]
  have h := late (edit (experiment q b)) 69881 (!(q ^^ b),extra q b)
    (flipped _ (recovers q b)) (by decide)
  simp only [Bool.not_eq_true'] at h
  exact h

theorem causal (q b : Bool) :
    (∃t,double (encoding.row [q,b]) t) ↔ ¬∃t,double (edit (encoding.row [q,b])) t := by
  rw [(xor q b).1,(counterfactual q b).1]
  simp

end Rule30.Penta.Toll.EyeLatch
