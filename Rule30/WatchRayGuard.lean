import Rule30.WatchRayBit

/-!
When a known prefix ends in a one, the OR at the upper boundary
masks the first unknown bit. This consumes only one known cell in a
rightward step. Otherwise reserve two cells.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

def nextWidth (m y : Nat) := if y.testBit (m-1) then m-1 else m-2

theorem hop_match {x y m : Nat} (h : Match x y m) :
    Match (hop x) (hop y) (nextWidth m y) := by
  intro i hi
  unfold nextWidth at hi
  rw [hop_bit,hop_bit,h i (by split at hi <;> omega),h (i+1) (by split at hi <;> omega)]
  by_cases e : i+2<m
  · rw [h _ e]
  split at hi
  · rename_i z
    rw [show i+1=m-1 by omega,z]
    simp [localRule]
  omega

def widths (m y : Nat) : Nat → Nat
  | 0 => m
  | n+1 => nextWidth (widths m y n) (walk y n)

theorem agrees {x y m : Nat} (h : Match x y m) (n : Nat) :
    Match (walk x n) (walk y n) (widths m y n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact hop_match ih

theorem history {x y m n : Nat} (h : Match x y m) (l : 2≤widths m y n) :
    ∀ u≤n,readout x u=readout y u := by
  intro u hu
  have loss (j : Nat) : widths m y (j+1)≤widths m y j := by
    rw [widths,nextWidth]
    split <;> omega
  have e : widths m y n≤widths m y u := by
    induction n with
    | zero => rw [show u=0 by omega];exact Nat.le_refl _
    | succ j ih =>
      by_cases g : u=j+1
      · rw [g];exact Nat.le_refl _
      exact Nat.le_trans (loss j) (ih (by have := loss j;omega) (by omega))
  rw [readout,readout,letter,letter,agrees h u 0 (by omega),agrees h u 1 (by omega)]

end Rule30.Watched.Control.Motion.Vault.Ray
