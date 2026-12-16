import Rule30.TrackNeedleInput

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

theorem weight (u : Word) : 2^(3*u.length)≤2*body u+1 := by
  induction u with
  | nil => decide
  | cons b u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show (2:Nat)^3=8 by decide,
      Queue.body]
    omega

theorem full (j : Nat) (u : Word) :
    2^(limit j u)<2*launch j u ∧ launch j u≤2^(limit j u) := by
  refine ⟨?_,(Queue.range ..).2⟩
  have d := weight u
  rw [Queue.limit,Nat.pow_add,Queue.formula,Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem strict (j : Nat) (b : Bool) (u : Word) :
    launch j (b::u)<2^(limit j (b::u)) := by
  rw [Queue.limit,List.length_cons,Nat.mul_succ,Nat.pow_add 2 j,Nat.pow_add 2 (3*u.length),
    show (2:Nat)^3=8 by decide,Queue.formula,Queue.body]
  have h := Queue.bounded u
  have v : b.toNat≤1 := by cases b <;> decide
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

theorem origin {u : Word} (h : u≠[]) :
    2^(base u)<epoch u ∧ epoch u<2^(base u+1) := by
  have z : 0<u.length := List.length_pos_iff.mpr h
  have g : limit 0 u=base u+1 := by unfold Queue.limit base;omega
  have a := (full 0 u).1
  have b : launch 0 u<2^(limit 0 u) := by
    obtain ⟨c,v,rfl⟩ := List.exists_cons_of_ne_nil h
    exact strict _ _ _
  rw [g,Nat.pow_succ] at a
  rw [g] at b
  unfold epoch;omega

end Rule30.TrackNeedle
