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

def cut (t j : Nat) := flip (run (place n true) t) (root n+↑j+↑t)
private def updated (t j : Nat) := Ray.walk (whole true) t ^^^ 2^(24152+j)
private theorem reached {t u : Nat} (j : Nat) (h : t+u=12076) :
    bed.Segment n bed.T (run (cut n t j) u) (Ray.walk (updated t j) u) := by
  have q := (((start n true).after t).changed j).after u
  rw [Nat.zero_add,h] at q
  exact q

canalWalk firstWord origin 170 1024
canalWalk rereadWord origin 182 1024

private def cut170_30 : Nat := wireTop% firstWord 24152 0x1ac7ae709df
private theorem cut170_30_value : updated 170 30=cut170_30 := by
  rw [updated,←origin_eq,firstWord_certified]
  decide +kernel

canalWalk cut170_30End cut170_30 11906 1024
private theorem cut170_30_check :
    bed.Recognized (Ray.walk (updated 170 30) 11906) 0 12 sleeps := by
  rw [cut170_30_value,cut170_30End_certified]
  decide +kernel

theorem cut170_30_silent : ¬Watched.alarm.eventually (cut n 170 30) :=
  (reached n (t:=170) (u:=11906) 30 (by decide)).reject (by decide) (by decide) cut170_30_check

private def cut170_29 : Nat := wireTop% firstWord 24152 0x1ac1ae709df
private theorem cut170_29_value : updated 170 29=cut170_29 := by
  rw [updated,←origin_eq,firstWord_certified]
  decide +kernel

canalWalk cut170_29End cut170_29 11906 1024
private theorem cut170_29_check :
    bed.Recognized (Ray.walk (updated 170 29) 11906) 0 12 sleeps := by
  rw [cut170_29_value,cut170_29End_certified]
  decide +kernel

theorem cut170_29_silent : ¬Watched.alarm.eventually (cut n 170 29) :=
  (reached n (t:=170) (u:=11906) 29 (by decide)).reject (by decide) (by decide) cut170_29_check

private def cut170_27 : Nat := wireTop% firstWord 24152 0x1ac32e709df
private theorem cut170_27_value : updated 170 27=cut170_27 := by
  rw [updated,←origin_eq,firstWord_certified]
  decide +kernel

canalWalk cut170_27End cut170_27 11906 1024
private theorem cut170_27_check :
    bed.Recognized (Ray.walk (updated 170 27) 11906) 0 12 sleeps := by
  rw [cut170_27_value,cut170_27End_certified]
  decide +kernel

theorem cut170_27_silent : ¬Watched.alarm.eventually (cut n 170 27) :=
  (reached n (t:=170) (u:=11906) 27 (by decide)).reject (by decide) (by decide) cut170_27_check

private def cut170_24 : Nat := wireTop% firstWord 24152 0x1ac3be709df
private theorem cut170_24_value : updated 170 24=cut170_24 := by
  rw [updated,←origin_eq,firstWord_certified]
  decide +kernel

canalWalk cut170_24End cut170_24 11906 1024
private theorem cut170_24_check :
    bed.Recognized (Ray.walk (updated 170 24) 11906) 0 12 sleeps := by
  rw [cut170_24_value,cut170_24End_certified]
  decide +kernel

theorem cut170_24_silent : ¬Watched.alarm.eventually (cut n 170 24) :=
  (reached n (t:=170) (u:=11906) 24 (by decide)).reject (by decide) (by decide) cut170_24_check

private def cut182_29 : Nat := wireTop% rereadWord 24152 0x1ad8ea05266
private theorem cut182_29_value : updated 182 29=cut182_29 := by
  rw [updated,←origin_eq,rereadWord_certified]
  decide +kernel

canalWalk cut182_29End cut182_29 11894 1024
private theorem cut182_29_check :
    bed.Recognized (Ray.walk (updated 182 29) 11894) 0 12 sleeps := by
  rw [cut182_29_value,cut182_29End_certified]
  decide +kernel

theorem cut182_29_silent : ¬Watched.alarm.eventually (cut n 182 29) :=
  (reached n (t:=182) (u:=11894) 29 (by decide)).reject (by decide) (by decide) cut182_29_check

private def cut182_27 : Nat := wireTop% rereadWord 24152 0x1ada6a05266
private theorem cut182_27_value : updated 182 27=cut182_27 := by
  rw [updated,←origin_eq,rereadWord_certified]
  decide +kernel

canalWalk cut182_27End cut182_27 11894 1024
private theorem cut182_27_check :
    bed.Recognized (Ray.walk (updated 182 27) 11894) 0 12 sleeps := by
  rw [cut182_27_value,cut182_27End_certified]
  decide +kernel

theorem cut182_27_silent : ¬Watched.alarm.eventually (cut n 182 27) :=
  (reached n (t:=182) (u:=11894) 27 (by decide)).reject (by decide) (by decide) cut182_27_check

private def cut182_24 : Nat := wireTop% rereadWord 24152 0x1adafa05266
private theorem cut182_24_value : updated 182 24=cut182_24 := by
  rw [updated,←origin_eq,rereadWord_certified]
  decide +kernel

canalWalk cut182_24End cut182_24 11894 1024
private theorem cut182_24_check :
    bed.Recognized (Ray.walk (updated 182 24) 11894) 0 12 sleeps := by
  rw [cut182_24_value,cut182_24End_certified]
  decide +kernel

theorem cut182_24_silent : ¬Watched.alarm.eventually (cut n 182 24) :=
  (reached n (t:=182) (u:=11894) 24 (by decide)).reject (by decide) (by decide) cut182_24_check

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Refrain
