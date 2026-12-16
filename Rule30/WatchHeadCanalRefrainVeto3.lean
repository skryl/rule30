import Rule30.WatchHeadCanalRefrainEdit

/-! Full eastern ray, with a certified station pulse or a forward
invariant locking the gate for every possible later eastern input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
open Chime (Input key)
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 80000
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

variable (n : Nat)

private def alt1011 : Nat := wireTop% copyWord 24152 0x1adfae4d199
private theorem alt1011_value : changed (true,false,true,true)=alt1011 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end1011 alt1011 9198 1024
private theorem end1011_check :
    bed.Recognized (Ray.walk (changed (true,false,true,true)) 9198) 1 193 sleeps := by
  rw [alt1011_value,end1011_certified]
  decide +kernel

theorem lock1011 : ¬Watched.alarm.eventually (revised n (true,false,true,true)) :=
  (altered n (true,false,true,true)).reject (by decide) (by decide) end1011_check

private def alt1100 : Nat := wireTop% copyWord 24152 0x1adfae54199
private theorem alt1100_value : changed (true,true,false,false)=alt1100 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end1100 alt1100 9198 1024
private theorem end1100_check :
    bed.Recognized (Ray.walk (changed (true,true,false,false)) 9198) 0 12 sleeps := by
  rw [alt1100_value,end1100_certified]
  decide +kernel

theorem lock1100 : ¬Watched.alarm.eventually (revised n (true,true,false,false)) :=
  (altered n (true,true,false,false)).reject (by decide) (by decide) end1100_check

private def alt1101 : Nat := wireTop% copyWord 24152 0x1adfae55199
private theorem alt1101_value : changed (true,true,false,true)=alt1101 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end1101 alt1101 9198 1024
private theorem end1101_check :
    bed.Recognized (Ray.walk (changed (true,true,false,true)) 9198) 0 12 sleeps := by
  rw [alt1101_value,end1101_certified]
  decide +kernel

theorem lock1101 : ¬Watched.alarm.eventually (revised n (true,true,false,true)) :=
  (altered n (true,true,false,true)).reject (by decide) (by decide) end1101_check

private def alt1110 : Nat := wireTop% copyWord 24152 0x1adfae5c199
private theorem alt1110_value : changed (true,true,true,false)=alt1110 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end1110 alt1110 9198 1024
private theorem end1110_check :
    bed.Recognized (Ray.walk (changed (true,true,true,false)) 9198) 0 25 sleeps := by
  rw [alt1110_value,end1110_certified]
  decide +kernel

theorem lock1110 : ¬Watched.alarm.eventually (revised n (true,true,true,false)) :=
  (altered n (true,true,true,false)).reject (by decide) (by decide) end1110_check

private def alt1111 : Nat := wireTop% copyWord 24152 0x1adfae5d199
private theorem alt1111_value : changed (true,true,true,true)=alt1111 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end1111 alt1111 9198 1024
private theorem end1111_check :
    bed.Recognized (Ray.walk (changed (true,true,true,true)) 9198) 0 25 sleeps := by
  rw [alt1111_value,end1111_certified]
  decide +kernel

theorem lock1111 : ¬Watched.alarm.eventually (revised n (true,true,true,true)) :=
  (altered n (true,true,true,true)).reject (by decide) (by decide) end1111_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
