import Rule30.CompassTritCounters

/-!
A command at address zero consumes one physical ternary digit.
For a nonempty low register, the low digit of X crosses into Y,
with its polarity reversed. This is part of the source dynamics.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Gray (Words)
open Sweep (target)

def divide : Nat → Words → Words
  | 0, v => ⟨v.x/3,0⟩
  | d+1, v => ⟨v.x/3,base d*(2-v.x%3)+v.y/3⟩

theorem radix (d : Nat) : base (d+1)=3*base d := Nat.pow_succ'

theorem trim {d : Nat} {v : Words} (h : v.y<base (d+1)) :
    combine (d+1) v/3=base d*v.x+(base d-1-v.y/3) := by
  rw [radix] at h
  rw [combine,radix,Nat.mul_assoc,Nat.mul_add_div (by decide : 0<3)]
  omega

theorem moved {d : Nat} {v : Words} (h : v.y<base (d+1)) :
    combine (d+1) (divide (d+1) v)=combine (d+1) v/3 ∧
      (divide (d+1) v).y<base (d+1) := by
  rw [trim h,divide,combine,radix]
  rw [radix] at h
  dsimp only
  have p : base d*v.x=3*base d*(v.x/3)+base d*(v.x%3) := by
    rw [Nat.mul_comm 3,Nat.mul_assoc,←Nat.mul_add,Nat.div_add_mod]
  have q : base d*(2-v.x%3)=2*base d-base d*(v.x%3) := by rw [Nat.mul_sub,Nat.mul_comm _ 2]
  have r := Nat.mul_le_mul_left (base d) (by omega : v.x%3≤2)
  rw [q,p]
  omega

theorem division (d c : Nat) : decode d (c/3)=divide d (decode d c) := by
  cases d with
  | zero => simp [decode,divide,base]
  | succ d =>
    obtain ⟨a,b⟩ := moved (bounded (d+1) c)
    rw [unique] at a
    rw [←a,decodes b]

def run (d : Nat) (v : Words) (edge : Bool) := if edge then divide d v else advance d v

theorem counterStep {n : Nat} (h : valid n) (d : Nat) :
    valid (step n) ∧
      registers d (step n)=run d (registers d n) (decide (target n=0)) := by
  obtain ⟨v,e⟩ := transition h
  rw [registers,registers,e,act,run]
  split
  · exact ⟨v,division _ _⟩
  exact ⟨v,increments _ _⟩

end Rule30.Rotor.Front.Pair.Compass.Trit
