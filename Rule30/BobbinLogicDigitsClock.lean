import Rule30.BobbinLogicDigitsCost

/-! The dates are real and strictly increase through the last test.
Each step takes 110 sweeps, not 110 raw binary commands. An explicit
per-step lower bound reflects the remaining duplicated operand stock. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quinary
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def date (p : CTS.Program) (k : Nat) (w : Word) (j : Nat) :=
  stamp (input p k w) (2+110*j)

theorem high_bound (q : Digit) (x : Word) : (scan q x).ones.length ≤ x.length := by
  induction x generalizing q with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    rw [scan,pre,List.length_cons]
    have a := ih (q+1)
    cases b
    · exact Nat.le.step a
    · exact Nat.succ_le_succ a

theorem later (x : Word) (i j : Nat) : stamp x i ≤ stamp x (i+j) := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [Nat.add_succ,stamp]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem charge (p : CTS.Program) (k : Nat) (w : Word) (j : Nat) (e : j ≤ k) :
    date p k w j + 5^(k-j+(line p w j).length) ≤ date p k w (j+1) := by
  have b : 5^(k-j+(line p w j).length) ≤ (snapshot p k w j).ones.length := by
    rw [run _ _ _ _ e,state]
    change _ ≤ (eval _ _).length
    rw [length,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (reserve p j (k-j))) (Nat.le_add_left ..)
  have a := high_bound (phase (date p k w j)) (line source (input p k w) (date p k w j))
  have h := later (input p k w) (2+110*j+1) 109
  rw [show 2+110*j+1+109 = 2+110*(j+1) by omega,stamp] at h
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans b a) _) h

theorem strict (p : CTS.Program) (k : Nat) (w : Word) (j : Nat) (e : j ≤ k) :
    date p k w j < date p k w (j+1) := by
  have a := charge p k w j e
  have b : 0 < 5^(k-j+(line p w j).length) := Nat.pow_pos (by decide)
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Quinary
