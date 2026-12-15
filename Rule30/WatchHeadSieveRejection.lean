import Rule30.WatchHeadSieveCases

/-! A finite continuation from a rejected trip can certify the permanent
absence of the guarded word. This must check all intervening ticks.
A mismatch at the trip alone would be insufficient. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Watched.Control (clock build Stable)

def avoid (ok : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, x => ok x
  | n+1, t, x =>
    (x/64%2^27 != 0x12ae8f) && (clock t || !x.testBit 0) &&
    avoid ok n (t+1) (Watched.tick (clock t) x)

theorem avoids {ok : Nat → Bool} {n t x : Nat} (h : avoid ok n t x=true)
    (a : ∀ z, ok z=true → ¬guarded.eventually (build (Watched.Control.ground (t+n)) z)) :
    ¬guarded.eventually (build (Watched.Control.ground t) x) := by
  induction n generalizing t x with
  | zero => exact a _ h
  | succ n ih =>
    rw [avoid,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
    have s : clock t=false → x.testBit 0=false :=
      fun e => h.1.2.resolve_left (by rw [e];decide)
    rintro ⟨j,f⟩
    cases j with
    | zero =>
      rw [run,compare] at f
      exact (bne_iff_ne.mp h.1.1) f
    | succ j =>
      rw [show j+1=1+j by omega,run_add,show run (build (Watched.Control.ground t) x) 1=
        build (Watched.Control.ground (t+1)) (Watched.tick (clock t) x) from Sentry.step t x s] at f
      rw [show t+(n+1)=t+1+n by omega] at a
      exact ih h.2 a ⟨j,f⟩

def endSafe (z : Nat) := decide (z%8192∈Watched.Control.A)

theorem rejected {n t x : Nat} (h : avoid endSafe n t x=true) (a : (t+n)%10=0) :
    ¬guarded.eventually (build (Watched.Control.ground t) x) := by
  have p : Watched.Control.ground (t+n)=Watched.Control.ground 0 := by
    funext i
    rw [Watched.Control.ground,Watched.Control.ground,Watched.Control.field,Watched.Control.field,a]
  apply avoids h
  rw [p]
  exact fun z k => safe (x:=z) (of_decide_eq_true (p:=z%8192∈Watched.Control.A) k)

def low (u : Nat) := (u%2^19==0x19fd9) && avoid endSafe 490 0 (pack u)
def high (u : Nat) := u%2^24==0xfb16d9
def reset (u : Nat) := (u%2^29==0x6b456d9) && inspect 369 high (afterTwo u/2^28)

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

theorem checkOne : inspect 861 reset (fuel true)=true := by decide +kernel
theorem checkZero : inspect 1107 low (fuel false)=true := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
