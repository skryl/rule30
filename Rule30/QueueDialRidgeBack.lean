import Rule30.QueueDialRidgeWait

/-! Release the inward tag from its current station. At each lower
station use the saved bit to wait one or two arrivals, then clear
that bit. The origin finishes with two additional arrivals. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
open Pulse (Word)
open Gong (release)
open Ripple (layer network history wait)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def back (x : Row) (s : Nat) : Nat → Nat → Nat → Prop
  | 0,t,u => wait (layer x 0) t 2 (6*u)
  | q+1,t,u =>
    ∃r,wait (layer x q) (t+1) ((saved x s q).toNat+1) r ∧ back x s q r u

def turn (y q : Nat) := Ripple.date q (prior y q-1)

theorem down (s y q l r : Nat) (p : 0<s) (e : y=s+2^(q+1)*l) (h : 2≤l) :
    wait (layer root q) (turn y (q+1)+1) ((saved root s q).toNat+1) r ↔
      r=turn y q := by
  have j := room s y (q+1) l p e h
  have v := phase s y q l p e
  have f : turn y (q+1)+1=Ripple.date q (2*(prior y (q+1)-1))+2 := by
    rw [turn,←(Ripple.twice q (prior y (q+1)-1)).1]
  rw [f,inward,turn,stored s q p,
    show 2*(prior y (q+1)-1)+1+prior s q%2=prior y q-1 by omega]

theorem returned (s y q l u : Nat) (p : 0<s) (e : y=s+2^q*l) (h : 2≤l) :
    back root s q (turn y q) u ↔ u=y := by
  induction q generalizing l with
  | zero =>
    have g := room s y 0 l p e h
    simp only [prior,Nat.pow_zero,Nat.div_one] at g
    rw [back,turn,Ripple.counted (network 0)]
    simp only [Ripple.date,prior,Nat.pow_zero,Nat.div_one,Nat.one_mul,Nat.zero_add]
    omega
  | succ q ih =>
    have g : y=s+2^q*(2*l) := by rw [e,Nat.pow_succ,Nat.mul_assoc]
    rw [back]
    simp only [down s y q l _ p e h]
    constructor
    · rintro ⟨r,rfl,z⟩
      exact (ih _ g (by omega)).mp z
    exact fun z => ⟨_,rfl,(ih _ g (by omega)).mpr z⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ridge
