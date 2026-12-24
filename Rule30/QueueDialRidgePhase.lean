import Rule30.QueueDialRippleResult

/-! Count arrivals strictly before the outward query reaches position q.
The counts are proof parameters. Locally, each position has just
the four previously received colors. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
open Pulse (Word)
open Gong (release)
open Ripple (layer network history wait)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def prior (s q : Nat) := (s-1)/2^q

theorem bounds (s q : Nat) (l : 0<s) :
    2^q*prior s q<s ∧ s≤2^q*(prior s q+1) := by
  have e := Nat.div_add_mod (s-1) (2^q)
  have f := Nat.mod_lt (s-1) (Nat.two_pow_pos q)
  rw [Nat.mul_succ]
  unfold prior;omega

theorem slot (s q : Nat) (l : 0<s) :
    Ripple.date q (prior s q)<6*s+q ∧ 6*s+q≤Ripple.date q (prior s q+1) := by
  have := bounds s q l
  unfold Ripple.date;omega

theorem offset (s q k : Nat) (h : 0<s) :
    prior (s+2^q*k) q=prior s q+k := by
  rw [prior,prior,show s+2^q*k-1=s-1+2^q*k by omega,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]

theorem pair (s q : Nat) :
    prior s q=2*prior s (q+1)+prior s q%2 := by
  unfold prior
  rw [Nat.pow_succ,←Nat.div_div_eq_div_mul]
  omega

theorem phase (s y q l : Nat) (p : 0<s) (e : y=s+2^(q+1)*l) :
    prior y q=2*prior y (q+1)+prior s q%2 := by
  have h : prior y q=prior s q+2*l := by
    rw [e,Nat.pow_succ,Nat.mul_assoc,offset _ _ _ p]
  have := pair y q
  omega

theorem room (s y q l : Nat) (p : 0<s) (e : y=s+2^q*l) (h : 2≤l) :
    2≤prior y q := by
  rw [e,offset _ _ _ p];omega

theorem active (q a : Nat) : layer root q (Ripple.date q (a+1))≠none := by
  obtain ⟨c,h⟩ := Ripple.present (2^q*(a+1)) (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  rw [Ripple.current (network q),show Ripple.label q (a+1)=some c from h];simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
