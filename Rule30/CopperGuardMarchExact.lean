import Rule30.CopperGuardMarchEncoding

/-!
For every positive multiple of seven the first alarm is at the
exact first empty tick. This uses stride 384 and the 129-tick
delay of one more station. The congruence follows from 2^14=1
modulo 43. The lower bound keeps the reporting station clean.
-/
namespace Rule30.Copper.GuardMarch
open Rotor.Front.Pair.Compass
open Queue.Binary (age body)

theorem lengthPairs (n : Nat) : (pairs n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih,Nat.mul_succ]

theorem digits (n : Nat) : 3*body (pairs n)+5=5*2^(2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,body,body,Bool.toNat_false,Bool.toNat_true,Nat.mul_succ 2,Nat.pow_add]
    omega

theorem big (n : Nat) (h : 7≤n) :
    256*age (count n) (produced n false)≤age (finish n) [] := by
  let a := produced n false
  have s : a.length=2+4*n := by simp [a,produced,lengthPairs];omega
  have t := (Queue.Binary.bounds a).2
  rw [s] at t
  have u : 2*body a+5≤2^(2+4*n+1+2) := by
    rw [Nat.pow_add _ _ 2]
    have := Nat.two_pow_pos (2+4*n+1)
    omega
  have r := Nat.mul_le_mul_left (2^count n) u
  rw [←Nat.pow_add] at r
  have z := Nat.pow_le_pow_right (show 0<(2:Nat) by decide)
    (show count n+(2+4*n+1+2)+8≤finish n by unfold finish;omega)
  rw [Nat.pow_add _ _ 8] at z
  change 256*(2^count n*(2*body a+5))≤2^finish n*5
  omega

theorem room (n : Nat) (h : 7≤n) : tick n+1≤(remaining n+56)/129 := by
  have l := big n h
  have e := launch n false
  have a : 0<age 0 (input n false) := by simp [age]
  unfold tick remaining
  omega

theorem residue (k j : Nat) : 2^(k+14*j)%43=2^k%43 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_add _ _ 14,Nat.mul_mod,ih]
    simp

theorem generatedResidue (m : Nat) :
    age (count (7*m)) (produced (7*m) false)%43=14 := by
  have z := digits (2*(7*m)+1)
  have w := residue 2 (2*m)
  rw [show 2*(2*(7*m)+1)=2+14*(2*m) by omega] at z
  have e : body (produced (7*m) false)%43=5 := by
    change body (pairs (2*(7*m)+1))%43=5
    omega
  rw [age,show count (7*m)=6+14*(6*m) by unfold count;omega,Nat.mul_mod,residue]
  have a : (2*body (produced (7*m) false)+5)%43=15 := by omega
  rw [a]

theorem emptyResidue (m : Nat) : age (finish (7*m)) []%43=33 := by
  rw [age,show finish (7*m)=8+14*(9*m) by unfold finish count;omega,Nat.mul_mod,residue]
  decide

theorem aligned (m : Nat) : remaining (7*m)%129=72 := by
  have z := generatedResidue m
  have g := emptyResidue m
  have h := positive (7*m)
  have e := launch (7*m) false
  have a := drainedAge (7*m)
  unfold remaining
  omega

theorem simultaneous (m : Nat) (a : 0<m) :
    due (7*m)=time (7*m) false (finish (7*m)) := by
  rw [←total,due,links,Nat.max_eq_right (room (7*m) (by omega))]
  have := aligned m
  omega

end Rule30.Copper.GuardMarch
