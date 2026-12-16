import Rule30.TrackNeedleFirst

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

/-- The cursor moves one site each tick. Only the low bit of the
remaining rule word sets the direction over the current interval. -/
def steer (z : Int) (b d : Nat) := if b%2=1 then z-↑d else z+↑d

theorem unit (z : Int) (b d : Nat) :
    steer z b (d+1)=steer z b d+steer 0 b 1 ∧
      (steer 0 b 1=1 ∨ steer 0 b 1= -1) := by
  unfold steer;split <;> omega

/-- Times in this relation are indices in a trace. The current state
stores a cursor z and the remaining bits b, without a time register. -/
inductive Walk (p : Nat → Int) : Nat → Nat → Int → Nat → Prop where
  | finish {t n : Nat} {z : Int} (a : t≤n) (f : z+↑(n-t)=0) : Walk p 0 t z n
  | move {t n s b : Nat} {z : Int} (l : 0<b) (a : First (Record p) (t+1) s)
      (next : Walk p (b/2) s (steer z b (s-t)) n) : Walk p b t z n

theorem Walk.unique {p : Nat → Int} {b t z n m}
    (x : Walk p b t z n) (y : Walk p b t z m) : n=m := by
  induction x generalizing m with
  | finish a f => cases y <;> omega
  | move l a _ ih =>
    cases y with
    | finish => omega
    | move _ g r =>
      have := a.unique g
      subst_vars
      exact ih r

theorem digits (R b : Nat) :
    2*R*b=2*(R*2)*(b/2)+(if b%2=1 then 2*R else 0) := by
  have a : 2*R*b=2*R*(2*(b/2)+b%2) := by congr 1;omega
  rw [a,Nat.mul_add,←Nat.mul_assoc, Nat.mul_assoc 2 R 2]
  split
  next e => rw [e,Nat.mul_one]
  next e => rw [show b%2=0 by omega,Nat.mul_zero]

theorem safety {b R : Nat} {z : Int} (g : 0<b) (u : z≤↑R) :
    steer z b R≤↑(R*2) ∧ (b/2=0 → steer z b R≤0) := by
  unfold steer;split <;> omega

theorem balance (t R b : Nat) (z : Int) :
    (↑t:Int)-z+↑(2*R*b)=↑(t+R)-steer z b R+↑(2*(R*2)*(b/2)) := by
  rw [digits]
  unfold steer;split <;> omega

end Rule30.TrackNeedle
