import Rule30.WatchHeadCanalRetimeTable

/-! Both eastern continuations are checked on every tick.
The gate instructions do not inspect the incoming bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime

def valid (g : Gate) (a : Bool) : Nat → Stage → List Stage → Bool
  | _,d,[] => decide (16≤d.width) && d.free.all fun v => d.val v%65536 == 0xadb
  | t,d,e::es => admits d g a t && (cleared d (port g t)).valid e (12+t) &&
      valid g a (t+1) e es

set_option maxRecDepth 8500
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem checked (g : Gate) (a : Bool) :
    valid g a 0 (beginStage a) (table g a)=true ∧ (table g a).length=due (out g a) := by
  cases g <;> cases a <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
