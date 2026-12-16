import Rule30.PentaTollEyeLatchSealed3
import Rule30.PentaTollEyeLatchBack

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

theorem rigid (q b : Bool) : Locked q b := by
  cases q <;> cases b
  · intro t _ i _; rfl
  · exact lock _ _ matches1
  · exact lock _ _ matches2
  exact lock _ _ matches3

/-- Choose a continuation independently of either input. The full
western half-line at the end of the second turn is exactly as requested.
No modification is made during the 139074 ticks. -/
theorem continueWith (y : Row) (q b : Bool) :
    Two.Feedback.Five.Held (run (connect y q b) 139074) y (address (q ^^ b) q) :=
  ⟨inserts y (rigid q b),(marks y q b).result⟩

/-- In particular any further sequence of ordinary and open Eye cards
can be put behind the operation, simultaneously for all four inputs. -/
theorem readyFor (p : Eye.Program) (q b : Bool) :
    Eye.Ready (run (connect (Eye.supply p 0) q b) 139074) p 0 (address (q ^^ b) q) :=
  continueWith _ q b

theorem readback (y : Row) (q b : Bool) :
    let x := connect y q b
    pairAt x 69537=(q,b) ∧ pairAt x 139074=(q ^^ b,q) :=
  pairResult (marks y q b)

end Rule30.Penta.Toll.EyeLatch
