import Rule30.CompassBellApertureSevenSoundPortRivetRepriseWatch

/-! Checked packet launches and permanent locks. Each diagnostic
is a single-site change on a separate history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise.Compact

set_option maxRecDepth 6000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1100000
set_option Elab.async false

theorem highCheck : Valid endWord 0 3 sends := by decide +kernel
theorem lowCheck : Valid (afterCut 0 916 20) 26 135 sleeps := by decide +kernel
theorem firstCheck : Valid (afterCut 98 818 15) 23 97 sends := by decide +kernel
theorem secondCheck : Valid (afterCut 882 34 0) 0 5 sleeps := by decide +kernel

variable (n : Nat)

theorem ordinary : Heard (run (board n true)) (127469+1677*n) := by
  rw [show 127469+1677*n=loss n 0 3 by unfold loss stations;omega]
  exact (history n).send (ends n) (by decide : 0≤52) highCheck

theorem negative : Steady (run (board n false)) := by
  have e : run (board n false)=call n 0 20 := by
    funext t
    simp [call,Pin.change,board,run]
  rw [e]
  exact (cutHistory n 0 20 (by decide)).hush (editedEnd n (t:=0) (u:=916) rfl 20)
    (by decide : 26≤52) lowCheck

theorem suppressed : Heard (call n 98 15) (124596+1677*n) := by
  rw [show 124596+1677*n=loss n 23 97 by unfold loss stations;omega]
  exact (cutHistory n 98 15 (by decide)).send (editedEnd n (t:=98) (u:=818) rfl 15)
    (by decide : 23≤52) firstCheck

theorem veto : Steady (call n 882 0) :=
  (cutHistory n 882 0 (by decide)).hush (editedEnd n (t:=882) (u:=34) rfl 0)
    (by decide : 0≤52) secondCheck

end Reprise.Compact

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
