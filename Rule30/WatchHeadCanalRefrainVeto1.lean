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

private def alt0000 : Nat := wireTop% copyWord 24152 0x1adfa644199
private theorem alt0000_value : changed (false,false,false,false)=alt0000 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end0000 alt0000 9198 1024
private theorem end0000_check :
    bed.Recognized (Ray.walk (changed (false,false,false,false)) 9198) 0 12 sleeps := by
  rw [alt0000_value,end0000_certified]
  decide +kernel

theorem lock0000 : ¬Watched.alarm.eventually (revised n (false,false,false,false)) :=
  (altered n (false,false,false,false)).reject (by decide) (by decide) end0000_check

private def alt0001 : Nat := wireTop% copyWord 24152 0x1adfa645199
private theorem alt0001_value : changed (false,false,false,true)=alt0001 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end0001 alt0001 9198 1024
private theorem end0001_check :
    bed.Recognized (Ray.walk (changed (false,false,false,true)) 9198) 0 12 sleeps := by
  rw [alt0001_value,end0001_certified]
  decide +kernel

theorem lock0001 : ¬Watched.alarm.eventually (revised n (false,false,false,true)) :=
  (altered n (false,false,false,true)).reject (by decide) (by decide) end0001_check

private def alt0010 : Nat := wireTop% copyWord 24152 0x1adfa64c199
private theorem alt0010_value : changed (false,false,true,false)=alt0010 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end0010 alt0010 9198 1024
private theorem end0010_check :
    bed.Recognized (Ray.walk (changed (false,false,true,false)) 9198) 0 12 sleeps := by
  rw [alt0010_value,end0010_certified]
  decide +kernel

theorem lock0010 : ¬Watched.alarm.eventually (revised n (false,false,true,false)) :=
  (altered n (false,false,true,false)).reject (by decide) (by decide) end0010_check

private def alt0011 : Nat := wireTop% copyWord 24152 0x1adfa64d199
private theorem alt0011_value : changed (false,false,true,true)=alt0011 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end0011 alt0011 9198 1024
private theorem end0011_check :
    bed.Recognized (Ray.walk (changed (false,false,true,true)) 9198) 0 12 sleeps := by
  rw [alt0011_value,end0011_certified]
  decide +kernel

theorem lock0011 : ¬Watched.alarm.eventually (revised n (false,false,true,true)) :=
  (altered n (false,false,true,true)).reject (by decide) (by decide) end0011_check

private def alt0100 : Nat := wireTop% copyWord 24152 0x1adfa654199
private theorem alt0100_value : changed (false,true,false,false)=alt0100 := by
  rw [changed,copy_eq]
  decide +kernel

canalWalk end0100 alt0100 9198 1024
private theorem end0100_check :
    bed.Recognized (Ray.walk (changed (false,true,false,false)) 9198) 0 25 sleeps := by
  rw [alt0100_value,end0100_certified]
  decide +kernel

theorem lock0100 : ¬Watched.alarm.eventually (revised n (false,true,false,false)) :=
  (altered n (false,true,false,false)).reject (by decide) (by decide) end0100_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
