import Rule30.CompassSweepEncoding

/-!
An arithmetic interpretation of the Sweep command. Exclude the
binary substring 101 from the rank. At positions with equal first
and third bits, triples 000, 010 and 111 give ternary digits 0, 1
and 2 respectively, low first. Other positions contribute no digit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (target step)

def valid (n : Nat) := ∀ i, n.testBit i=true → n.testBit (i+2)=true → n.testBit (i+1)=true

def emit (n c : Nat) :=
  if n%8=0 then 3*c else if n%8=2 then 3*c+1 else if n%8=7 then 3*c+2 else c

def code (n : Nat) : Nat :=
  if n=0 then 0 else emit n (code (n/2))
termination_by n
decreasing_by omega

theorem split (n : Nat) : code n=emit n (code (n/2)) := by
  by_cases h : n=0
  · rw [h,show 0/2=0 by decide]
    have e : code 0=0 := by rw [code,if_pos rfl]
    rw [e];rfl
  rw [code,if_neg h]

theorem digit (n : Nat) :
    emit n (code (n/2))=
      if n.testBit 0 then
        if n.testBit 1 && n.testBit 2 then 3*code (n/2)+2 else code (n/2)
      else if n.testBit 2 then code (n/2)
      else 3*code (n/2)+(n.testBit 1).toNat := by
  rw [emit,Nat.testBit_zero,Nat.testBit_add_one,Nat.testBit_add_one n 1,
    Nat.testBit_add_one,Nat.testBit_zero,Nat.testBit_zero]
  by_cases a : n%2=1 <;> by_cases b : n/2%2=1 <;> by_cases c : n/2/2%2=1 <;>
    simp [a,b,c] <;> repeat' first | omega | split

theorem tail (n i : Nat) : (n/2).testBit i=n.testBit (i+1) :=
  (Nat.testBit_add_one n i).symm

theorem good (n : Nat) : valid n ↔ n%8≠5 ∧ valid (n/2) := by
  have e : (n.testBit 0=true → n.testBit 2=true → n.testBit 1=true) ↔ n%8≠5 := by
    rw [Nat.testBit_add_one n 1,Nat.testBit_add_one n 0,Nat.testBit_add_one (n/2) 0]
    simp [Nat.testBit_zero];omega
  constructor
  · intro h
    exact ⟨e.mp (h 0),fun i => by rw [tail,tail,tail];exact h (i+1)⟩
  rintro ⟨a,b⟩ i
  cases i with
  | zero => exact e.mpr a
  | succ i =>
    have p := b i
    rw [tail,tail,tail] at p
    exact p

theorem initial : valid 0 ∧ code 0=0 := by
  exact ⟨fun i h => by simp at h,by rw [code,if_pos rfl]⟩

theorem edge (n : Nat) : target n=0 ↔ n.testBit 0=false ∧ n.testBit 2=false := by
  constructor
  · intro h
    have a := Sweep.valid n
    rw [h] at a
    exact a
  intro h
  have := Sweep.minimal (i:=0) h.1 h.2
  omega

end Rule30.Rotor.Front.Pair.Compass.Trit
