import Rule30.WatchHeadCanalRefrainVeto1
import Rule30.WatchHeadCanalRefrainVeto2
import Rule30.WatchHeadCanalRefrainVeto3

/-! Exhaustive single-tick replacements at the second append. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
open Chime (Input key)

theorem veto (n : Nat) (w : Input) (h : w≠key) :
    ¬Watched.alarm.eventually (revised n w) := by
  rcases w with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d
  · exact lock0000 n
  · exact lock0001 n
  · exact lock0010 n
  · exact lock0011 n
  · exact lock0100 n
  · exact lock0101 n
  · exact False.elim (h rfl)
  · exact lock0111 n
  · exact lock1000 n
  · exact lock1001 n
  · exact lock1010 n
  · exact lock1011 n
  · exact lock1100 n
  · exact lock1101 n
  · exact lock1110 n
  · exact lock1111 n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
