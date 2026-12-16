import Rule30.TrackRaySweep

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

def depth (j : Nat) := TrackBeacon.clock.distance j

theorem tap (j : Nat) : TrackBeacon.clock.tap j= -↑(depth j) := by
  rw [Queue.Fast.Clock.tap,show TrackBeacon.clock.d=0 by rfl,Int.zero_sub];rfl

theorem growing {i j : Nat} (l : i<j) : depth i<depth j := by
  have z := TrackBeacon.clock.decreasing l
  rw [tap,tap] at z
  omega

theorem unit : depth 0=1 := by decide

theorem deep (j : Nat) : j+1≤depth j := by
  induction j with
  | zero => exact Nat.le_of_eq unit.symm
  | succ j ih => have := growing (show j<j+1 by omega);omega

set_option maxRecDepth 4096 in
theorem ample (j : Nat) : 4≤depth (j+1) := by
  have d : depth 1=4 := by decide +kernel
  cases j with
  | zero => exact Nat.le_of_eq d.symm
  | succ j => have := growing (show 1<j+1+1 by omega);omega

theorem near (j : Nat) : depth j/2≤2^j := by
  have d : depth j≤1+2*2^j :=
    (Odometer.first_spec (TrackBeacon.clock.delta j) (TrackBeacon.clock.B j)).1
  omega

theorem short (t : Nat) (l : 0<t) : depth (level t)/2≤t := by
  obtain ⟨m,f⟩ := odd t l
  have g := Nat.mul_le_mul_left (2^(level t)) (show 1≤2*m+1 by omega)
  rw [Nat.mul_one] at g
  exact Nat.le_trans (near _) (by omega)

end Rule30.TrackRay
