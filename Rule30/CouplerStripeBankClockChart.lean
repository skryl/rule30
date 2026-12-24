import Rule30.CouplerStripeBankClockLoad
import Rule30.GridRevisitMajorityHigherShiftStoreClock

/-! Identify the first three addresses on every marked continuation with the existing finite chart. At every sufficiently late phase zero the three literal sites perform ordinary binary increment. -/
namespace Rule30.WriteChain.Bank.ClockLoad
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Degree (Word Table atWord observe block)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Grid.Revisit.Majority.Higher.Shift.Store

variable {x : Row}

theorem marked (h : splitAtOne x) : Transit.Wake.Mark x 0 := by
  have e : ray background 0=background := by funext j;simp [ray,Rule30.run]
  exact ⟨by rw [e];exact h.1,by rw [e];exact h.2⟩

theorem locate (h : splitAtOne x) (n : Nat) :
    (↑(rank x n) : Int)=Transit.Wake.address x n := by
  have a := clock h n
  apply (marked h).index (t:=ready x n)
  constructor
  · constructor
    · rw [Transit.Wake.Closed,←Carrier.add]
      exact a.prior
    rw [←Carrier.add]
    exact (show ∀u v : Bool,u=(!v) → u≠v by decide) _ _ (a.flip _ (Nat.le_refl _))
  intro t
  rw [←Carrier.add]
  exact a.guard (Nat.le_add_right _ t)

theorem coordinates (h : splitAtOne x) :
    rank x 0=30 ∧ rank x 1=118 ∧ rank x 2=214124 := by
  have m := Chart.positions (marked h)
  have a := locate h 0
  have b := locate h 1
  have c := locate h 2
  omega

theorem third : tap 2=214124 := (coordinates defect).2.2

theorem literalCount (h : splitAtOne x) {t : Nat} (l : 16*214124≤t) (e : 4∣t) :
    let w := observe x t
    let v := observe x (t+4)
    v 0=(!w 0) ∧ v 1=(w 1 ^^ w 0) ∧ v 2=(w 2 ^^ (w 0 && w 1)) := by
  have a := Chart.increment (marked h) l (by rwa [Nat.zero_add])
  obtain ⟨i,j,k⟩ := coordinates h
  dsimp only [observe]
  rw [Carrier.add,i,j,k]
  exact ⟨a.low,a.middle,a.high⟩

end Rule30.WriteChain.Bank.ClockLoad
