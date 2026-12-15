import Rule30.CompassBellCode

/-!
Move the marked state onto the simultaneous zero of both clocks.
Only the terminal rank changes. Keep all original Bell symbols,
previews, pop lengths and six-bit addresses.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port

def terminal (z j : Nat) := (if odd j then 2 else 22)+26*z

theorem terminal_range (z j : Nat) :
    2+26*z≤terminal z j ∧ terminal z j≤22+26*z ∧ terminal z j%2=0 := by
  unfold terminal
  split <;> omega

theorem terminal_residue (z j : Nat) :
    (unit j*(terminal z j+1)+3)%13=0 := by
  rw [Nat.add_mod,Nat.mul_mod,alternates]
  unfold terminal sign
  cases odd j <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Port
