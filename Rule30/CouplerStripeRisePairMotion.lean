import Rule30.CouplerStripeRisePairRound

/-! Signal geometry in the frame of the moving origin.
The observer uses positions, a finite number of states and speeds
from minus one through plus two on the ordinary lattice. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def width (m : Nat) := 65536*2^m

def half (m : Nat) := 32768*2^m

def grow (m u : Nat) := width m + (u-u/3)

def site (t d : Nat) := (↑t : Int)-↑d

def weight (m : Nat) := 2*width m

theorem sizes (m : Nat) : 0<half m ∧ width m=2*half m ∧
    width (m+1)=2*width m ∧ weight m=tick (2^m) := by
  have y : 0<2^m := Nat.pow_pos (by decide)
  unfold weight width half tick
  rw [Nat.pow_succ]
  omega

theorem flightOut (s k : Nat) : site (s+k) (2*k)=(↑s:Int)-↑k := by
  unfold site
  omega

theorem returnTrip (t d u : Nat) (e : u≤d) :
    site (t+u) (d-u)=site t d+2*↑u ∧ (d-u=0 ↔ u=d) := by
  unfold site
  omega

theorem delay (s k : Nat) : s+k+2*k=s+3*k := by omega

theorem beat (m : Nat) : width m + width m=weight m := by
  unfold weight
  omega

theorem capture (m u : Nat) :
    (2*u=width m ↔ u=half m) ∧ (2*u<width m ↔ u<half m) := by
  have := (sizes m).2.1
  omega

theorem start (m : Nat) : grow m 0=width m := by simp [grow]

theorem speed (m u : Nat) :
    grow m (u+1)=grow m u+(if u%3=2 then 0 else 1) := by
  unfold grow
  split <;> omega

theorem meet (m u : Nat) (e : u≤3*half m) :
    (half m+u=grow m u ↔ u=3*half m) ∧
    (u<3*half m → half m+u<grow m u) := by
  have := (sizes m).2.1
  unfold grow
  omega

theorem double (m : Nat) :
    half m+3*half m=weight m ∧ grow m (3*half m)=width (m+1) ∧
    weight m+width (m+1)=2*weight m := by
  have h := sizes m
  unfold weight grow
  omega

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair
