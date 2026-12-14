import Rule30.CompassDuetDisplay

/-!
Neither mode gives a subsequence of the other's return ranks.
At every comparison the following two states have residues that
never occur in the other mode, for any upper count or program.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)

theorem avoids (p : Program) (x i : Nat) :
    (track false p x i)%8≠5 ∧ (track false p x i)%8≠6 ∧
      (track true p x i)%8≠3 ∧ (track true p x i)%8≠4 := by
  have u : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
  rcases u with e|e|e|e|e|e <;> simp [track,e,order,baseAt] <;> omega

theorem incomparable (p q : Program) (x y r i : Nat) :
    track false p x (6*r+1)≠track true q y i ∧
      track false p x (6*r+2)≠track true q y i ∧
      track true p x (6*r+1)≠track false q y i ∧
      track true p x (6*r+2)≠track false q y i := by
  have u := avoids q y i
  simp only [slotAt _ _ _ _ (by decide : 1<6),slotAt _ _ _ _ (by decide : 2<6),
    order,if_true,Bool.false_eq_true,if_false,baseAt]
  omega

theorem common (p : Program) (x r : Nat) {i : Nat} (h : i=0 ∨ 3≤i ∧ i≤5) :
    track false p x (6*r+i)=track true p x (6*r+i) ∧
      date false p x (6*r+i)=date true p x (6*r+i) := by
  have g : track false p x (6*r+i)=track true p x (6*r+i) := by
    rw [slotAt _ _ _ _ (by omega),slotAt _ _ _ _ (by omega)]
    have u : i=0 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases u with rfl|rfl|rfl|rfl <;> rfl
  refine ⟨g,?_⟩
  rw [date,date,Radix.Panel.span,Radix.Panel.span,spacing,spacing,g]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Duet
