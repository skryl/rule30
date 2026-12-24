import Rule30.CouplerStripeBankClockDigits

/-! Every row with the same western background and defect eventually obeys the same four-phase table. A repeating loaded prefix can be checked from the moment of installation. -/
namespace Rule30.WriteChain.Bank.ClockLoad
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Degree (Word Table atWord observe block)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Grid.Revisit.Majority.Higher.Shift.Store

theorem copyDigits {x y : Row} (g : Agree 214124 x y) :
    digits x=digits y := by
  rw [digits,digits,g 30 (by decide),g 118 (by decide),g 214124 (by decide)]

theorem transport {x y : Row} {p : Nat} (g : Agree 214124 x y) (a : law p y) :
    law p x := by
  rw [law,copyDigits (g.after 1),copyDigits (g.after 4),copyDigits g]
  exact a

theorem sampleAt (t : Nat) : three t=digits (ray Chart.sample t) := by
  dsimp only [three,digits]
  rw [Chart.bit,Chart.bit,Chart.bit]
  rfl

theorem eachPhase (t : Nat) : law (t%4) (ray Chart.sample t) := by
  have g : Transit.Wake.Closed Chart.sample (32*(t/32)) 214124 :=
    Chart.thirdRail.double.multiple (t/32)
  have e : Agree 214124 (ray Chart.sample t) (ray Chart.sample (t%32)) := by
    intro j a
    have u := g.repeat (t%32) j a
    rwa [Nat.mod_add_div] at u
  apply transport e
  rw [law,←Carrier.add,←Carrier.add,←sampleAt,←sampleAt,←sampleAt,
    show t%4=t%32%4 by omega]
  exact enumeration ⟨_,by omega⟩

theorem everyTick {x : Row} (h : splitAtOne x) {t : Nat} (l : 16*214124≤t) :
    law (t%4) (ray x t) := by
  obtain ⟨q,e⟩ := Chart.settled (marked h) l
  apply transport e
  rw [show t%4=(0+t+4*q)%4 by omega]
  exact eachPhase _

end Rule30.WriteChain.Bank.ClockLoad
