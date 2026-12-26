import Rule30.SuccinctBalanceCheckField
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRun
import Rule30.Plan.Packed

/-! Kernel evaluation of the two instructions at the same clock. A count contact changes the update of the first register. -/
namespace Rule30.Succinct.Charge.Check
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
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge
open WriteChain.Select.Bank.Vote.East.Ruler.Program
open Drive.Return
open Rule30.Plan.Packed (pack pack_bit)

def patch (z : Nat) := pack (fun i => z.testBit (31-i)) 28
def state (p q a b e : Bool) := Drive.walk (Selector.code p q a b e) 426
def fired (p q a b e : Bool) := Rings.advance (active false) (patch (state p q a b e))

set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

theorem checked (p q a b e : Bool) :
    Growth.Range.readCell (evolve (Growth.Range.pack (fired p q a b e) 26) 18) 27=
      (a ^^ Selector.command p q, !(a ^^ Selector.command p q)) ∧
    (Drive.walk (Selector.code p q a b e) 449).testBit 4= (!a) := by
  cases p <;> cases q <;> cases a <;> cases b <;> cases e <;> decide +kernel

end Rule30.Succinct.Charge.Check
