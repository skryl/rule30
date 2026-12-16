import Rule30.CopperFuseSync
import Rule30.CouplerNand

/-! The phase-two NAND occupies the same relative place as the Flag contact.
Both pins are free and the entire eastern reference is unchanged. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
def plate (k : Nat) (a b : Bool) : Row := fun i =>
  if i≤31 then lay 0 2 (Coupler.Nand.key true a b) i else Flag.plate k true i

variable (k : Nat) (a b : Bool)

theorem ready : Coupler.Nand.Gate (plate k a b) 0 true a b := by
  constructor
  · intro i
    rw [plate,if_pos (by omega),Queue.Tower.Sentry.Canal.lower]
  intro i l
  rw [plate,if_pos (by omega),Queue.Tower.Sentry.Canal.upper]

theorem contacts : plate k a b 31=a ∧ plate k a b 29=(!b) :=
  (ready k a b).contacts

theorem stopped (i : Int) (l : 29-↑(offset k)+↑(lag k)<i) : plate k a b i=false := by
  have u := Flag.priorCrown k
  have v := Flag.number k
  rw [plate,if_neg (by omega)]
  exact Flag.stopped _ _ _ l

theorem unchanged (i : Int) (h : i≠29) (g : i≠31) :
    plate k a b i=plate k true true i := by
  by_cases p : 31<i
  · rw [plate,plate,if_neg (by omega),if_neg (by omega)]
  by_cases u : i≤0
  · rw [plate,plate,if_pos (by omega),if_pos (by omega),lay,lay,if_pos u,if_pos u]
  have t : ∀ a b : Bool, ∀ j : Fin 31, j.val≠28 → j.val≠30 →
      (Coupler.Nand.key true a b).testBit j.val=
        (Coupler.Nand.key true true true).testBit j.val := by decide +kernel
  rw [plate,plate,if_pos (by omega),if_pos (by omega),lay,lay,if_neg u,if_neg u]
  exact t _ _ ⟨(i-0-1).toNat,by omega⟩ (by simp;omega) (by simp;omega)

theorem signal (h : active a b) :
    trace (plate k a b) 0 2 74 ∧ Queue.Tower.Sentry.Canal.Pulse (run (plate k a b) 74) 0 :=
  (ready k a b).fire h

theorem shut : Off (plate k true true) 0 := (ready k true true).lock.1

end Rule30.Copper.Fuse
