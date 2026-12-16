import Rule30.CouplerFlareResult

/-! Confirm a pulse by two further readings of the same column.
Only offsets from the first double zero appear in the observer. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option exponentiation.threshold 512


def west : Nat := 0x39b9948797ce216b7969083e8c4e8ef7c8f07373290f2f9c42d6f2d2107d189d1def91e0e6e6521e5f3885ade5a420fa
def combine (z : Nat) := west ||| (z <<< 384)

theorem joined {x : Row} {z : Nat} (a : Armed x (site 0)) (h : Top x (site 0) z) :
    Top x (-375) (combine z) := by
  have w : ∀ i : Fin 384, bit (47+(-375+↑i.val-site 0))=west.testBit i.val := by
    decide +kernel
  intro i
  rw [combine,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases u : i<384
  · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,
      a.1 _ (by unfold site;omega)]
    exact w ⟨i,u⟩
  have v : west<2^384 := by decide
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v (Nat.pow_le_pow_right (by decide)
      (show 384≤i by omega))),Bool.false_or,decide_eq_true (by omega),Bool.true_and,
      show (-375:Int)+↑i=site 0+↑(i-384:Nat) by unfold site;omega]
  exact h _

def confirm (z : Nat) :=
  (Ray.walk (combine z) 131).testBit 246 && (Ray.walk (combine z) 132).testBit 245

def confirms (y : Nat → Row) (t : Nat) := y (t+93) 2=true ∧ y (t+94) 2=true

def accepts (y : Nat → Row) := ∃ t,detectsFirst y t ∧ confirms y t

theorem checkPair {x : Row} {z : Nat} (a : Armed x (site 0)) (h : Top x (site 0) z) :
    confirms (run x) 38 ↔ confirm z=true := by
  have v := joined a h
  have g : run x 131 2=(Ray.walk (combine z) 131).testBit 246 := v.run 131 246
  have r : run x 132 2=(Ray.walk (combine z) 132).testBit 245 := v.run 132 245
  change run x 131 2=true ∧ run x 132 2=true ↔ _=true
  rw [g,r,confirm,Bool.and_eq_true]

def verifies (f : Fault) := Rounds.waits (fun z => confirm z == decide (f=0)) (slot f)
  (walkEdit f 6)

theorem tested (f : Fault) : verifies f=true := by
  have cases : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨ f=7 ∨
      f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 := by
    revert f;decide +kernel
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Rule30.Coupler.FlareMark
