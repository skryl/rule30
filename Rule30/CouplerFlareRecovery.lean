import Rule30.CouplerFlareDates

/-! The leading tap of the regenerated word controls the date
of the retry. Toggling it removes the report at 16105 and
a later one appears at 16581. -/
namespace Rule30.Coupler.FlareMark.Repeat
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem recoveryVeto : hits (late erase)=(1:Nat) <<< 16581 := by decide +kernel

end Rule30.Coupler.FlareMark.Repeat
