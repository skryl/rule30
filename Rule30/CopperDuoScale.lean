import Rule30.CopperDuoAlarm

/-! For any common odd strobe count e, construct an odd stride P so
that one physical setup tick followed by e strobes lands on a
complete strip return. The recurrence uses only integer arithmetic. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)

structure Scale (e k : Nat) where
  P : Nat
  w : Nat
  odd : P%2=1
  positive : 0<w
  law : P*e+1=2^(k+1)*w

variable {e k : Nat}

def deepen (h : e%2=1) (s : Scale e k) : Scale e (k+1) := by
  by_cases g : s.w%2=0
  · refine ⟨s.P,s.w/2,s.odd,?_,?_⟩
    · have := s.positive;omega
    rw [s.law,Nat.pow_succ _ (k+1),Nat.mul_assoc,show 2*(s.w/2)=s.w by omega]
  refine ⟨s.P+2^(k+1),(s.w+e)/2,?_,?_,?_⟩
  · have := s.odd
    rw [Nat.pow_succ];omega
  · have := s.positive;omega
  rw [Nat.add_mul,show s.P*e+2^(k+1)*e+1=s.P*e+1+2^(k+1)*e by omega,
    s.law,←Nat.mul_add,Nat.pow_succ _ (k+1),Nat.mul_assoc,
    show 2*((s.w+e)/2)=s.w+e by omega]

def calibrate (h : e%2=1) : (k : Nat) → Scale e k
  | 0 => ⟨1,(e+1)/2,rfl,by omega,by omega⟩
  | k+1 => deepen h (calibrate h k)

def layout (j : Nat) (s : Scale e (j+300)) : Setup := ⟨j,s.w,s.positive⟩

set_option exponentiation.threshold 512 in
theorem synchronized (j : Nat) (s : Scale e (j+300)) :
    1+s.P*e=Loop.span (layout j s) := by
  change 1+s.P*e=2^(j+1)*2^300*s.w
  rw [Nat.add_comm 1,s.law,←Nat.pow_add,show j+300+1=j+1+300 by omega]

end Rule30.Copper.Duo
