import Rule30.SuccinctBalanceCheckWrite
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMachineCycle

/-! Phase 1772 needs only low padding for the five-register controller. The trigger depends on the population, and the observation site and tick depend only on length. -/
namespace Rule30.Succinct.Charge.Check.Switching
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Checker hiding right
open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth (triple)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
open WriteChain.Select.Bank.Vote hiding seed
open WriteChain.Switch.Register (right start advance add)
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4100
attribute [local irreducible] Rule30.run right

open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge hiding phase
open WriteChain.Select.Bank.Vote.East.Ruler.Program hiding start same
open Drive.Return hiding start
open Rule30.Plan.Packed (pack pack_bit)
attribute [local irreducible] Drive.cell
open Selector (Machine)
set_option maxRecDepth 10000

def cycles (n : Nat) := 266+12383*((n+1001)/1024)
def widthFor (n : Nat) := 22+1024*((n+1001)/1024)
def align (w : List Bool) := w++List.replicate (widthFor w.length-w.length) false
def time (n : Nat) := 8192*cycles n+1771

theorem bounded (n : Nat) : n≤widthFor n ∧ widthFor n≤n+1023 := by unfold widthFor;omega

theorem weight (w : List Bool) : (align w).count true=w.count true := by
  simp [align,List.count_append,List.count_replicate]

theorem delay (w : List Bool) :
    total (align w)=time w.length+58*(w.count true/2)+52*(w.count true%2) := by
  have e := (bounded w.length).1
  have a : (align w).length=widthFor w.length := by
    simp only [align,List.length_append,List.length_replicate]
    omega
  unfold total Rings.Pilot.Route.Runner.Product.Checker.date amount
  rw [weight,a]
  unfold widthFor time cycles
  by_cases h : w.count true%2=1
  · rw [decide_eq_true (by omega),age,show true.toNat=1 by decide];omega
  rw [decide_eq_false (by omega),age,show false.toNat=0 by decide];omega

theorem quiet (w : List Bool) : time w.length≤total (align w) := by rw [delay];omega
theorem early {w : List Bool} (h : trigger w=true) :
    time w.length=total (align w) ∧
    Rings.Pilot.Route.Runner.Product.Checker.low ((align w).count true)=false := by
  rw [trigger,decide_eq_true_eq] at h
  rw [delay,weight,h]
  exact ⟨by omega,by decide⟩

theorem late {w : List Bool} (h : trigger w=false) : time w.length+52≤total (align w) := by
  rw [trigger,decide_eq_false_iff_not] at h
  rw [delay]
  omega

end Rule30.Succinct.Charge.Check.Switching
