import Rule30.TrackFlagReturn

/-! The launch date has a known most significant bit, even though
its exact value depends on all input and calibration bits. -/
namespace Rule30.TrackFlag.Scale
open TrackBeacon
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {P : Word} (h : P≠[])

private theorem body (h : P≠[]) :
    2^(3*P.length)≤2*Queue.body P ∧ Queue.body P+2≤2^(3*P.length) := by
  induction P with
  | nil => contradiction
  | cons b P ih =>
    rw [Queue.body,List.length_cons,Nat.mul_succ,Nat.pow_add,show (2:Nat)^3=8 from rfl]
    have y := Queue.bounded P
    have t : 2^(3*P.length)≤2*Queue.body P+1 := by
      by_cases d : P=[]
      · rw [d];decide
      exact Nat.le_trans (ih d).1 (Nat.le_succ _)
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

include h

theorem span (v : Word) :
    2^(3*(P.length+v.length)+14)≤code P v ∧
    code P v+42131<2^(3*(P.length+v.length)+15) := by
  induction v with
  | nil =>
    have := body h
    simp only [List.length_nil,Nat.add_zero]
    rw [code,Nat.pow_add,Nat.pow_add,
      show (2:Nat)^14=16384 from rfl,show (2:Nat)^15=32768 from rfl]
    omega
  | cons b v ih =>
    rw [code,List.length_cons,
      show 3*(P.length+(v.length+1))+14=3*(P.length+v.length)+14+3 by omega,
      show 3*(P.length+(v.length+1))+15=3*(P.length+v.length)+15+3 by omega,
      Nat.pow_add (2:Nat) (3*(P.length+v.length)+14) 3,
      Nat.pow_add (2:Nat) (3*(P.length+v.length)+15) 3,show (2:Nat)^3=8 from rfl]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem msb (c : Queue.Fast.Clock) (k : Nat) (v : Word) (m : Nat) :
    (2^m*age c k P v).log2=m+3*k+3*(P.length+v.length)+14 := by
  have e := span h v
  have y := limits c k
  rw [age,←Nat.mul_assoc,←Nat.pow_add]
  let n := m+3*k
  let l := 3*(P.length+v.length)+14
  have t := Nat.mul_le_mul_left (2^n) (show 2^l≤bias c k+code P v by unfold l; omega)
  have u := Nat.mul_lt_mul_of_pos_left (show bias c k+code P v<2^(l+1) by change _<2^(3*(P.length+v.length)+15);omega) (Nat.two_pow_pos n)
  rw [←Nat.pow_add] at t u
  have f := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) t)
  have a := (Nat.le_log2 f).mpr t
  have b := (Nat.log2_lt f).mpr u
  unfold n l at a b
  omega

theorem exactTime {j : Nat} {v : Word} {c : Queue.Fast.Clock}
    (e : reads c (c.row j) 0 P v=true)
    (g : j.log2=3*(P.length+v.length)+14) : j=age c 0 P v := by
  have u := span h v
  have z := limits c 0
  rw [reads,c.residue] at e
  have hi : j<2^(3*0+width P v) := by
    by_cases d : j=0
    · rw [d];exact Nat.two_pow_pos _
    exact (Nat.log2_lt d).mp (by unfold width;omega)
  have lo : age c 0 P v<2^(3*0+width P v) := by
    rw [age,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.lt_of_lt_of_le (show bias c 0+code P v<2^(3*(P.length+v.length)+15) by omega)
      (Nat.pow_le_pow_right (by decide) (by unfold width;omega))
  rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt lo] at e

end Rule30.TrackFlag.Scale
