import Rule30.CompassBellApertureSevenSoundPortRivetEncorePassage

/-! On the positive input the first and second paths implement
redundant delivery. Losing one path still gives a stationary
report. Losing both keeps the station quiet forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Encore
open Reprise.Compact (Valid Heard Steady loss)
open Watched.Control.Motion.Vault (Ray.walk)

def hit1 := drop patch 124 2177
def hit2 := drop patch 882 2199
def hit12 := drop hit1 758 2199
def direct := drop patch 98 2214

set_option maxRecDepth 6000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
set_option Elab.async false

private theorem onCheck : Valid (Ray.walk patch 916) 22 150 sends := by decide +kernel
private theorem secondCheck : Valid (Ray.walk hit2 34) 22 150 sends := by decide +kernel
private theorem firstCheck : Valid (Ray.walk hit1 792) 0 3 sends := by decide +kernel
private theorem bothCheck : Valid (Ray.walk hit12 34) 0 5 sleeps := by decide +kernel
private theorem directCheck : Valid (Ray.walk direct 818) 23 8 sleeps := by decide +kernel
private theorem lowCheck : Valid (Ray.walk off 916) 26 239 sleeps := by decide +kernel

variable (n : Nat)

theorem firstTime : loss n 22 150=124778+1677*n := by
  unfold Reprise.Compact.loss Reprise.Compact.stations
  omega

theorem secondTime : loss n 0 3=127469+1677*n := by
  unfold Reprise.Compact.loss Reprise.Compact.stations
  omega

theorem full : Heard (run (bare n)) (124778+1677*n) := by
  have a := (beginAt n).advance 916
  rw [←firstTime]
  exact a.history.send a.finish (by decide : 22≤52) onCheck

theorem fallback : Heard (miss n) (127469+1677*n) := by
  have a := (((beginAt n).advance 124).switch 2177 (by decide)).advance 792
  rw [←secondTime]
  exact a.history.send a.finish (by decide : 0≤52) firstCheck

theorem unaffected : Heard (later n) (124778+1677*n) := by
  have a := (((beginAt n).advance 882).switch 2199 (by decide)).advance 34
  rw [←firstTime]
  exact a.history.send a.finish (by decide : 22≤52) secondCheck

theorem lost : Steady (both n) := by
  have a := (((((beginAt n).advance 124).switch 2177 (by decide)).advance 758).switch
    2199 (by decide)).advance 34
  exact a.history.hush a.finish (by decide : 0≤52) bothCheck

theorem veto : Steady (early n) := by
  have a := (((beginAt n).advance 98).switch 2214 (by decide)).advance 818
  exact a.history.hush a.finish (by decide : 23≤52) directCheck

theorem negative : Steady (run (row n false)) := by
  have a := (neg n).advance 916
  exact a.history.hush a.finish (by decide : 26≤52) lowCheck

end Encore

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
