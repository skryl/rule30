import Rule30.TrackSpoolQuotientDelaySignal

/-! A 12-cell interval under the phase-34 boundary. Its full clock
has 32 phases of 34 ticks each. Sampling every 3060 ticks selects a
subcycle of length 16. Four of its raw sites hold binary digits. -/
namespace Rule30.TrackSpool.Quotient.Delay.Digits
open HiddenTile HiddenFollow.Phase
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def stamp (k : Nat) :=
  ([3748,3629,3816,3684,3761,3639,3835,3699,
    3754,3617,3811,3694,3773,3642,3824,3704,
    3749,3628,3817,3685,3760,3638,3834,3698,
    3755,3616,3810,3695,3772,3643,3825,3705] : List Nat)[k%32]!

def table (d : Nat) := stamp (90*d)
def layer (k : Nat) : Nat → Nat
  | 0 => stamp k
  | r+1 => tick (4096*pair (18+r)+layer k r)%4096

def clock (t : Nat) := layer (t/34%32) (t%34)

set_option maxHeartbeats 40000000 in
theorem tour : ∀ k : Fin 32,∀ u : Fin 34,
    let t := 34*k.val+u.val
    clock t<4096 ∧ ∀q : Fin 4,eff q.val=pair (18+t) →
    tick (4096*q.val+clock t)%4096=clock (t+1) := by
  decide +kernel

theorem bits : ∀ d : Fin 16,
    let w := table d.val
    w.testBit 6=d.val.testBit 0 ∧ w.testBit 4=d.val.testBit 1 ∧
    w.testBit 3=d.val.testBit 2 ∧ w.testBit 0=d.val.testBit 3 := by
  decide +kernel

end Rule30.TrackSpool.Quotient.Delay.Digits
