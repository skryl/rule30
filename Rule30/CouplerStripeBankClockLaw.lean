import Rule30.CouplerStripeBankClockTransition
import Rule30.CouplerStripeBankClockCount

/-! Transfer the verified one-step and four-step tables to all installed banks of at least three taps, including a freshly loaded literal target. There is no further wait at installation. -/
namespace Rule30.WriteChain.Bank.ClockLoad
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Degree (Word Table atWord observe block)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x : Row} {t n : Nat} {w : Word} {q : Bool}

theorem calibrated (l : 2≤n) (t : Nat) (w : Word) (q : Bool) :
    16*214124≤Shield.align t n w q := by
  have r : rank seed 2=214124 := third
  have a := settled defect l
  have e : ready seed 2=3425968 := by rw [ready,r];rfl
  unfold Shield.align phase base
  split <;> omega

theorem fromLoad (h : installed x t n w q) (l : 2≤n) (u : Nat) :
    law ((t+u)%4) (ray x (t+u)) := by
  have a := (Shield.start h).after u (Nat.zero_le u)
  have v : 214124≤tap n := by
    rcases Nat.eq_or_lt_of_le l with e|b
    · rw [←e,third];exact Nat.le_refl _
    have g : tap 2<tap n := taller defect b
    rw [third] at g
    omega
  have f : Agree 214124 (ray x (t+u)) (ray seed (Shield.align t n w q+u)) :=
    fun _ p => a _ (by omega)
  have e := Relay.register t n w q
  have k := calibrated l t w q
  apply transport f
  rw [show (t+u)%4=(Shield.align t n w q+u)%4 by omega]
  exact everyTick defect (by omega)

theorem prepared (l : 2≤n) (w : Word) (u : Nat) :
    law (u%4) (ray (Degree.prepare n w) u) := by
  simpa only [Nat.zero_add] using fromLoad (Degree.start n w) l u

theorem encoded (l : 2≤n) (w : Word) (u : Nat) :
    law (u%4) (ray (encode n w) u) := by
  simpa only [Nat.zero_add] using fromLoad (installedAt n w) l u

end Rule30.WriteChain.Bank.ClockLoad
