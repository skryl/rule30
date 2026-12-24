import Rule30.CouplerStripeSelectBankVoteEastCadenceClock

/-! A single square bounds the required delivery cost.
The bound uses the slow rank, even after the twentyfold time
change. It is independent of every bit in the loaded interval. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Cadence
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def radius (s j m n : Nat) := j+2*slow s m+2*n+5
def weight (s j : Nat) := 64*(s+j+8)^2
def Room (s j r m n : Nat) := radius s j m n ^ 2≤tick s r

theorem scaled {s j m n : Nat} (l : n≤m) :
    radius s j m n≤8*(s+j+8)*4^m := by
  have h : m<4^m := Nat.lt_pow_self (by decide)
  have a := Nat.mul_le_mul_left (s+j+8) (show 1≤4^m by omega)
  rw [Nat.mul_one] at a
  have b := Nat.mul_le_mul_right (4^m) (show s≤s+j+8 by omega)
  have g := Nat.mul_le_mul_right (4^m) (show 1≤s+j+8 by omega)
  rw [Nat.one_mul] at g
  rw [radius,slow,Nat.mul_assoc 8]
  omega

theorem square {s j m n : Nat} (l : n≤m) :
    radius s j m n ^ 2≤weight s j*16^m := by
  have b := Nat.pow_le_pow_left (scaled (s:=s) (j:=j) l) 2
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm m 2,Nat.pow_mul,
    show (4:Nat)^2=16 by decide,show (8:Nat)^2=64 by decide] at b
  exact b

theorem room {s j r m n : Nat} (l : Room s j r m n) {i : Nat} (g : r≤i) :
    Room s j i m n := Nat.le_trans l (ordered s g)

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
