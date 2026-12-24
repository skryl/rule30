import Rule30.CouplerStripeBankGateStable
import Rule30.CouplerStripeBankClockLaw
import Rule30.CouplerStripeQuartetSignalResult

/-! At every sufficiently late time, any marked row is a genuine installed register through the third address. Its lower word consists of the actual physical readings. -/
namespace Rule30.WriteChain.Bank.Gate
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open ForkCheck
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

open Grid.Revisit.Majority.Higher.Shift.Store
open ClockLoad (marked third coordinates)
open Relay (record)

variable {x : Row} {t : Nat}

theorem markedPins (q r s : Bool) : splitAtOne (pins q r s) := by
  refine ⟨west q r s,?_⟩
  cases q <;> cases r <;> cases s <;> decide +kernel

theorem reference (h : splitAtOne x) (l : 16*214124≤t) :
    ∃u : Nat,t≤u ∧ u%4=t%4 ∧ Agree 214124 (ray x t) (ray seed u) := by
  obtain ⟨d,a⟩ := Chart.settled (marked h) l
  obtain ⟨e,b⟩ := Chart.settled (marked defect) l
  let w := 4*d+28*e
  refine ⟨t+w,Nat.le_add_right _ _,by unfold w;omega,?_⟩
  have z := b.after w
  rw [←Carrier.add,←Carrier.add,show 0+t+4*e+w=0+t+4*d+32*e by unfold w;omega] at z
  have g : Transit.Wake.Closed Chart.sample (32*e) 214124 :=
    Chart.thirdRail.double.multiple e
  intro i v
  exact (a i v).trans (((g.repeat (0+t+4*d)) i v).symm.trans (z i v).symm)

theorem installation (h : splitAtOne x) (l : 16*214124+1≤t) :
    installed x t 2 (record x t) (ray x t 214124) := by
  obtain ⟨u,a,b,c⟩ := reference h (show 16*214124≤t by omega)
  have k := (coordinates h).2.2
  have r : ready seed 2=3425968 := by
    rw [ready,show rank seed 2=214124 from third];rfl
  refine ⟨Relay.canonical b (by omega) ?_,by rw [third];rfl,?_⟩
  · intro i v
    rw [third] at v
    exact c _ (by omega)
  have q := clock h 2
  have f : Quartet.Source x (ready x 2+span 2+1) (rank x 2) (span 2) :=
    Quartet.start (fun _ e => q.guard e) q.flip
  rw [third,←k]
  exact f.stays (by rw [ready,k,show span 2=16 by rfl];omega)

theorem send {y : Row} (h : splitAtOne x) (g : splitAtOne y)
    (l : 16*214124+1≤t) (d : ray x t 214124≠ray y t 214124) (m : Nat) (v : 2≤m) :
    Quartet.Signal.Separates x y t t m :=
  Quartet.Signal.every (installation h l) (installation g l) v (fun z => d z.1)

end Rule30.WriteChain.Bank.Gate
