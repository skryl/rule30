import Rule30.CompassTritAction

/-!
Prefixing a mismatch introduces no new ternary digit. Its effect
on the first two binary positions is a four-cycle, so any requested
pair can be prepared before inserting one ternary digit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (mismatch)

def pad (n : Nat) := 2*n+(1-n/2%2)
def pads (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => pad (pads n k)

def align (n r : Nat) :=
  if n%4=r then n else if pad n%4=r then pad n else
  if pad (pad n)%4=r then pad (pad n) else pad (pad (pad n))

theorem padded (n : Nat) :
    pad n/2=n ∧ pad n%8≠5 ∧ code (pad n)=code n ∧ mismatch (pad n) 0=true := by
  have p : pad n/2=n := by unfold pad;omega
  refine ⟨p,by unfold pad;omega,?_,?_⟩
  · rw [split,p,emit]
    have a : pad n%8≠0 := by unfold pad;omega
    have b : pad n%8≠2 := by unfold pad;omega
    have c : pad n%8≠7 := by unfold pad;omega
    rw [if_neg a,if_neg b,if_neg c]
  rw [Sweep.bits,←tail,p, Nat.testBit_add_one,Nat.testBit_zero,Nat.testBit_zero]
  by_cases v : n/2%2=1
  · simp [v,show pad n%2≠1 by unfold pad;omega]
  simp [v,show pad n%2=1 by unfold pad;omega]

theorem correct {n : Nat} (h : valid n) : valid (pad n) := by
  rw [good,(padded n).1]
  exact ⟨(padded n).2.1,h⟩

theorem spaced {n : Nat} (h : valid n) (k : Nat) :
    valid (pads n k) ∧ code (pads n k)=code n ∧ ∀ i<k, mismatch (pads n k) i=true := by
  induction k with
  | zero => exact ⟨h,rfl,fun _ v => by omega⟩
  | succ k ih =>
    rw [pads]
    refine ⟨correct ih.1,(padded _).2.2.1.trans ih.2.1,?_⟩
    intro i hi
    cases i with
    | zero => exact (padded _).2.2.2
    | succ i =>
      rw [Sweep.bits,←tail,show i+1+2=i+2+1 by omega,←tail,(padded _).1,←Sweep.bits]
      exact ih.2.2 i (by omega)

theorem aligned (n r : Nat) (v : r<4) : align n r%4=r := by
  unfold align
  split
  · assumption
  split
  · assumption
  split
  · assumption
  have c (m : Nat) : pad m%4=(if m%4=0 then 1 else if m%4=1 then 3 else
      if m%4=2 then 0 else 2) := by
    unfold pad
    split <;> first | omega | split
    all_goals first | omega | split
    all_goals omega
  have u : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases u with a|a|a|a <;> simp [c,a] at * <;> omega

theorem same {n : Nat} (h : valid n) (r : Nat) :
    valid (align n r) ∧ code (align n r)=code n := by
  have a := correct h
  have b := correct a
  unfold align
  split
  · exact ⟨h,rfl⟩
  split
  · exact ⟨a,(padded _).2.2.1⟩
  split
  · exact ⟨b,(padded _).2.2.1.trans (padded _).2.2.1⟩
  exact ⟨correct b,(padded _).2.2.1.trans
    ((padded _).2.2.1.trans (padded _).2.2.1)⟩

end Rule30.Rotor.Front.Pair.Compass.Trit
