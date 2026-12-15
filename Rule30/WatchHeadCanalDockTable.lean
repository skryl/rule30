import Rule30.WatchHeadCanalDockClock

/-! Certificates can be checked in smaller consecutive parts.
All checks use ordinary packed Rule 30 steps. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)

private theorem advance (z j : Nat) : Ray.walk z (j+1)=Ray.walk (Ray.hop z) j := by
  induction j with
  | zero => rfl
  | succ j h => exact congrArg Ray.hop h

theorem walkAdd {x y z a b : Nat} (h : Ray.walk x a=y) (g : Ray.walk y b=z) :
    Ray.walk x (a+b)=z := by
  rw [←h] at g
  rw [←g]
  induction b generalizing z with
  | zero => rfl
  | succ b ih =>
    change Ray.hop (Ray.walk x (a+b))=Ray.hop (Ray.walk (Ray.walk x a) b)
    exact congrArg Ray.hop (ih rfl)

def check : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,r,z => ((z>>>(k+1+r))%2^15 != 1494) && check k r (Ray.hop z)

theorem checkAdd {x y a b : Nat} (p : check a b x=true)
    (h : Ray.walk x a=y) (g : scan b y=true) : scan (a+b) x=true := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add,show x=y from h,g]
  | succ a ih =>
    rw [check,Bool.and_eq_true] at p
    rw [advance] at h
    rw [Nat.succ_add,scan,Bool.and_eq_true,show a+b+1=a+1+b by omega]
    exact ⟨p.1,ih p.2 h⟩

namespace Two

def start := 0x5d70043d0f16b144fa6c97fdb0ea407b1c986067156772de625cf49ea684483bb43cd81754a5615779d1b79e8c6c4187e000830fdceb3cd
def stop := 0x5d1ac97cf1ff49a8c2b47c1a60b6370011be52bbdc20ab75b928b48e0fcbfc35775b07498c298b7d7e28c9729c37163b37de68c181d05d7

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def deck : Deck where
  gap := 432
  start := start
  stop := stop
  bound := by decide +kernel
  walk := by decide +kernel
  safe := by decide +kernel
  head := by decide +kernel
  clear := by decide +kernel

theorem first : Slot deck 0 4 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem second : Slot deck 432 10 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

end Two
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
