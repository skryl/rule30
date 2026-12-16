import Rule30.CopperPrismResult

/-! Limitation of this calibration. The fitted age already determines the observed result, so this construction cannot replace an unscheduled delivery proof. -/
namespace Rule30.Copper.Prism
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
/-- A diagnostic on the installation, without evaluating Rule 30. -/
def residue (j : Nat) := ((age 0 (input w)+elapsed p w j) / 2^command j)%4

theorem residueAt (j : Nat) :
    residue p w j=if head p w j then 1 else 3 := by
  rw [residue,timing,age,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),head]
  cases tape p w j with
  | nil => rfl
  | cons b u => cases b <;> simp [body,Bool.toNat] <;> omega

theorem calendar (j : Nat) : Heard p w j ↔ residue p w j=3 := by
  rw [Heard,alarm,←low,residueAt]
  cases head p w j <;> decide

theorem sameTime (p' : Target) (w' : Word) (j : Nat)
    (h : age 0 (input w)+elapsed p w j=age 0 (input w')+elapsed p' w' j) :
    Heard p w j ↔ Heard p' w' j := by
  rw [calendar,calendar,residue,residue,h]

theorem obstruction (p' : Target) (j : Nat)
    (h : elapsed p w j=elapsed p' w j) : Heard p w j ↔ Heard p' w j :=
  sameTime p w p' w j (by rw [h])

end Rule30.Copper.Prism
