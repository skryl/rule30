import Rule30.SuccinctBalanceCheckVisits

/-! At a second phase, a live count reverses the order of two operand reads and controls a following write. Only the first five post-contact trits are assumed. -/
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

namespace Router

def input (r : Machine) := pack (fun i => (Drive.walk r.data 454).testBit (36-i)) 37
def activeField (r : Machine) :=
  Rings.advance (Rings.Pilot.Route.Runner.Product.Checker.active false) (input r)
def physical (r : Machine) (f i : Nat) :=
  Growth.Range.readCell (evolve (Growth.Range.pack (activeField r) 35) f) i
def emit (r : Machine) (f i : Nat) (a b : Bool) : Bool :=
  physical r (f-5) i == (a,!a) && ((Drive.walk r.data (454+f)).testBit (36-i) == b)

def satisfies (r : Machine) : Bool :=
  emit r 24 34 (!(r.u ^^ r.z)) (!(r.u ^^ r.g)) &&
  emit r 26 34 (r.u ^^ r.g) (r.u ^^ r.z) &&
  emit r 28 35 (!r.v) (!(r.v ^^ r.u ^^ r.g)) &&
  emit r 26 33 (r.g ^^ r.z) (!(r.g ^^ r.z))

set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

theorem correct (r : Machine) : satisfies r=true := by
  rcases r with ⟨g,z,u,v,w⟩
  cases g <;> cases z <;> cases u <;> cases v <;> cases w <;> decide +kernel

end Router

end Rule30.Succinct.Charge.Check.Switching
