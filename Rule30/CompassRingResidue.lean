import Rule30.CompassRingBody

/-!
The next-symbol term of a digit cancels the contribution of its
suffix modulo thirteen. Multiplication by sixteen cycles with order
three. The two head values and the terminal occupy disjoint sets.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open Pulse (Word)

def headCode : Option Bool → Nat
  | none => 12
  | some false => 7
  | some true => 9

def label (j : Nat) (h : Option Bool) := scale (j%3)*(headCode h+1)%13

theorem cancel (b : Bool) (h : Option Bool) :
    (digit b h+16*headCode h)%13=headCode (some b) := by
  cases h with
  | none => cases b <;> decide
  | some u => cases b <;> cases u <;> decide

theorem reduced (w : Word) : body w%13=headCode w.head? := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [body,List.head?_cons,←cancel b w.head?,←ih]
    omega

theorem cycle (j : Nat) : scale (j+3)=scale j*4096 := by
  rw [stepScale,stepScale,stepScale,Nat.mul_assoc,Nat.mul_assoc]

theorem rotating (j : Nat) : scale j%13=scale (j%3)%13 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases z : j<3
    · rw [Nat.mod_eq_of_lt z]
    have u := ih (j-3) (by omega)
    rw [show j= j-3+3 by omega,cycle,show (j-3+3)%3=(j-3)%3 by omega]
    omega

theorem residue (j : Nat) (w : Word) : launch j w%13=label j w.head? := by
  rw [launch,label,Nat.mul_mod,rotating,show (body w+1)%13=(headCode w.head?+1)%13 by
    rw [←reduced];omega,←Nat.mul_mod]

theorem emptyLabel (j : Nat) : label j none=0 := by
  rw [label,headCode,Nat.mul_mod]
  simp

theorem marker (j : Nat) (w : Word) :
    HeadPilot.marker (row j w)=label j w.head? := by
  rw [row,HeadPilot.read,residue]

end Rule30.Rotor.Front.Pair.Compass.Ring
