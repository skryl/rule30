import Rule30.WatchHeadCanalEncoreVeto1
import Rule30.WatchHeadCanalEncoreVeto2
import Rule30.WatchHeadCanalEncoreVeto3
import Rule30.WatchHeadCanalEncoreVeto4
import Rule30.WatchHeadCanalEncoreVeto5
import Rule30.WatchHeadCanalEncoreVeto6

/-! Every alternative assignment at the second physical append. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
open Chime (Input key)

theorem veto (n : Nat) (m : Bool) (w : Input) (h : w≠key) :
    ¬Watched.alarm.eventually (revised n m true w) := by
  rcases w with ⟨a,b,c,d⟩
  cases m <;> cases a <;> cases b <;> cases c <;> cases d
  · exact solidOn0000_lock n
  · exact solidOn0001_lock n
  · exact solidOn0010_lock n
  · exact solidOn0011_lock n
  · exact solidOn0100_lock n
  · exact solidOn0101_lock n
  · exact False.elim (h rfl)
  · exact solidOn0111_lock n
  · exact solidOn1000_lock n
  · exact solidOn1001_lock n
  · exact solidOn1010_lock n
  · exact solidOn1011_lock n
  · exact solidOn1100_lock n
  · exact solidOn1101_lock n
  · exact solidOn1110_lock n
  · exact solidOn1111_lock n
  · exact missOn0000_lock n
  · exact missOn0001_lock n
  · exact missOn0010_lock n
  · exact missOn0011_lock n
  · exact missOn0100_lock n
  · exact missOn0101_lock n
  · exact False.elim (h rfl)
  · exact missOn0111_lock n
  · exact missOn1000_lock n
  · exact missOn1001_lock n
  · exact missOn1010_lock n
  · exact missOn1011_lock n
  · exact missOn1100_lock n
  · exact missOn1101_lock n
  · exact missOn1110_lock n
  · exact missOn1111_lock n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
