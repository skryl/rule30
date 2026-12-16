import Rule30.WatchHeadCanalDyadContact

/-! After regenerating both records a second time, their lead
bits reappear literally on the two new rays. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
open Watched.Control.Motion.Vault (Ray.walk)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option Elab.async false

private def orbit00 : Nat := forkNat% 0xdd0d077ba098970
canalWalk orbit00End orbit00 28050 1024
private theorem orbit00_read :
    Ray.walk (fuel false false) (restored false false)=orbit00End :=
  orbit00End_certified

private def orbit01 : Nat := forkNat% 0xdd4d077ba098970
canalWalk orbit01End orbit01 23970 1024
private theorem orbit01_read :
    Ray.walk (fuel false true) (restored false true)=orbit01End :=
  orbit01End_certified

private def orbit10 : Nat := forkNat% 0xdf0d077ba098970
canalWalk orbit10End orbit10 27030 1024
private theorem orbit10_read :
    Ray.walk (fuel true false) (restored true false)=orbit10End :=
  orbit10End_certified

private def orbit11 : Nat := forkNat% 0xdf4d077ba098970
canalWalk orbit11End orbit11 22950 1024
private theorem orbit11_read :
    Ray.walk (fuel true true) (restored true true)=orbit11End :=
  orbit11End_certified

theorem returnBits (a b : Bool) :
    let c := sender a b
    let t := restored a b
    run c.x t (c.tap 9+↑t)=a ∧ run c.x t (c.tap 11+↑t)=b := by
  dsimp only
  obtain ⟨_,_,_,_,u,v⟩ := positions a b
  rw [show (sender a b).x=board a b from rfl,u,v,sample,sample]
  cases a <;> cases b
  · rw [orbit00_read];decide +kernel
  · rw [orbit01_read];decide +kernel
  · rw [orbit10_read];decide +kernel
  rw [orbit11_read];decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
