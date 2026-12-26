import Rule30.SuccinctBalanceCheckSupply
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayTable

/-! Use the dot-product write directly as the first selector of an unbounded physical sequence. Later tables are whatever the evolving cells supply. -/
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
open Rings.Pilot.Route.Runner.Product (Pairs dot)
open Selector

theorem Band.handoff {j i : Int} {m : Nat} {x : Row} (h : Band x j m)
    (l : i+1<j) (t n : Nat) :
    Relay.output x (j+↑m) i t (n+1)=
      Relay.applyBit (Relay.entry x (j+↑m) i t n) (Relay.output x (j+↑m) i t n) := by
  have z := h.dispatch l t n
  dsimp only at z
  rw [Relay.address,←Relay.formula,Relay.choose] at z
  exact z

def firstSite (k : Nat) := (-↑(ray k):Int)-35
def firstTick (m k : Nat) := stamp m k+481
def writeBit (r : Machine) (k : Nat) := !(r.v ^^ (decide (k≠0) && (r.u ^^ r.g)))

theorem chain (r : Machine) (w : List Bool) (v : Pairs) :
    let x := row r w v
    let i := firstSite v.length
    let t := firstTick w.length v.length
    let j := edge w.length+9
    let answer := Relay.output x j i t
    answer 0=writeBit r (w.count true+dot v) ∧
    ∀n, t+2*n≤Relay.date x j i t n ∧
      run x (Relay.date x j i t n) (i-3*↑n+↑(Relay.date x j i t n))=answer n ∧
      answer (n+1)=Relay.applyBit (Relay.entry x j i t n) (answer n) := by
  refine ⟨?_,?_⟩
  · simp only [Relay.output,Relay.state,Relay.port,Relay.date,
      show ∀i, Relay.site i 0=i by intro i;unfold Relay.site;omega,right]
    exact report r w v
  intro n
  refine ⟨Relay.unbounded _ _ _ _ _,?_,?_⟩
  · unfold Relay.output Relay.state Relay.port Relay.site right
    rfl
  · exact (supply r w v).handoff (i:=firstSite v.length)
      (by unfold firstSite edge;omega) (firstTick w.length v.length) n

end Router

end Rule30.Succinct.Charge.Check.Switching
