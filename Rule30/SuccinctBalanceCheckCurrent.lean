import Rule30.SuccinctBalanceCheckWrite
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMachineCycle

/-! A physical bit of the running five-register panel selects a product. A zero contact changes its second factor from U to Z. Both operands are current state values. -/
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

def backing (r : Machine) := (Drive.walk r.data 1798).testBit 0
def selected (r : Machine) (z : Bool) := if z then r.z else r.u
def nextV (r : Machine) (z : Bool) := r.v ^^ (r.g && selected r z)
def nextU (r : Machine) (z : Bool) := r.u ^^ r.g ^^ (!z && !r.z)
def nextZ (r : Machine) (z : Bool) := r.z ^^ (z && !r.g)
def digit (r : Machine) (z : Bool) : Nat → Bool
  | 0 => backing r
  | 1 => nextV r z
  | 2 => nextU r z
  | _ => nextZ r z

def image (r : Machine) := pack (fun i => (Drive.walk r.data 1772).testBit (36-i)) 37
def field (r : Machine) := Rings.advance (Rings.Pilot.Route.Runner.Product.Checker.active false) (image r)
def front (r : Machine) := evolve (Growth.Range.pack (field r) 35) 21

set_option maxHeartbeats 40000000
set_option maxRecDepth 42000

theorem stages (r : Machine) :
    ∀j : Fin 4, Growth.Range.readCell (front r) (36-j.val)=
       (digit r true j.val,!digit r true j.val) ∧
      (Drive.walk r.data 1798).testBit j.val=digit r false j.val := by
  rcases r with ⟨g,z,u,v,w⟩
  cases g <;> cases z <;> cases u <;> cases v <;> cases w <;> decide +kernel

end Rule30.Succinct.Charge.Check.Switching
