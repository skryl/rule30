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

private def alt0101 : Nat := wireTop% copyWord 24152 0x1adfa655199
private theorem alt0101_value : changed (false,true,false,true)=alt0101 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end0101 alt0101 9198 1024
private theorem end0101_check :
    bed.Recognized (Ray.walk (changed (false,true,false,true)) 9198) 0 12 sleeps := by
  rw [alt0101_value,end0101_certified]
  decide +kernel

theorem lock0101 : ¬Watched.alarm.eventually (revised n (false,true,false,true)) :=
  (altered n (false,true,false,true)).reject (by decide) (by decide) end0101_check

private def alt0111 : Nat := wireTop% copyWord 24152 0x1adfa65d199
private theorem alt0111_value : changed (false,true,true,true)=alt0111 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end0111 alt0111 9198 1024
private theorem end0111_check :
    bed.Recognized (Ray.walk (changed (false,true,true,true)) 9198) 0 376 sleeps := by
  rw [alt0111_value,end0111_certified]
  decide +kernel

theorem lock0111 : ¬Watched.alarm.eventually (revised n (false,true,true,true)) :=
  (altered n (false,true,true,true)).reject (by decide) (by decide) end0111_check

private def alt1000 : Nat := wireTop% copyWord 24152 0x1adfae44199
private theorem alt1000_value : changed (true,false,false,false)=alt1000 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end1000 alt1000 9198 1024
private theorem end1000_check :
    bed.Recognized (Ray.walk (changed (true,false,false,false)) 9198) 0 12 sleeps := by
  rw [alt1000_value,end1000_certified]
  decide +kernel

theorem lock1000 : ¬Watched.alarm.eventually (revised n (true,false,false,false)) :=
  (altered n (true,false,false,false)).reject (by decide) (by decide) end1000_check

private def alt1001 : Nat := wireTop% copyWord 24152 0x1adfae45199
private theorem alt1001_value : changed (true,false,false,true)=alt1001 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end1001 alt1001 9198 1024
private theorem end1001_check :
    bed.Recognized (Ray.walk (changed (true,false,false,true)) 9198) 0 12 sleeps := by
  rw [alt1001_value,end1001_certified]
  decide +kernel

theorem lock1001 : ¬Watched.alarm.eventually (revised n (true,false,false,true)) :=
  (altered n (true,false,false,true)).reject (by decide) (by decide) end1001_check

private def alt1010 : Nat := wireTop% copyWord 24152 0x1adfae4c199
private theorem alt1010_value : changed (true,false,true,false)=alt1010 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end1010 alt1010 9198 1024
private theorem end1010_check :
    bed.Recognized (Ray.walk (changed (true,false,true,false)) 9198) 0 12 sleeps := by
  rw [alt1010_value,end1010_certified]
  decide +kernel

theorem lock1010 : ¬Watched.alarm.eventually (revised n (true,false,true,false)) :=
  (altered n (true,false,true,false)).reject (by decide) (by decide) end1010_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
