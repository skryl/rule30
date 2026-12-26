import Rule30.SuccinctBalanceCheckCompute
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayRun

/-! Drive every relay from a recurrent high somewhere in an interval, even with no permanently high site. -/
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

/-- There need only be one high somewhere in the fixed interval at each
instant. Its position can vary from instant to instant. -/
def Band (x : Row) (j : Int) (m : Nat) :=
  ∀t : Nat, ∃i : Int, j≤i ∧ i≤j+↑m ∧ right x t i=true

variable {x : Row} {j i : Int} {m : Nat}

theorem Band.due (h : Band x j m) (l : i+1<j) (t : Nat) :
    Flow.First x i t (Flow.wait x (j+↑m) i t) := by
  unfold Flow.wait
  apply Flow.first (n:=((j+↑m)-i-1).toNat)
  apply Classical.byContradiction
  intro e
  obtain ⟨s,b,c,g⟩ := h t
  let n := (s-i-2).toNat
  have f : Flow.Flat x (i+1) t (n+1) true := by
    intro u r
    cases y : right x (t+u) (i+1) with
    | true => rfl
    | false => exact False.elim (e ⟨u,by unfold n at r;omega,y⟩)
  have v := Flow.forced f
  rw [show i+1+↑(n+1:Nat)=s by unfold n;omega,g] at v
  contradiction

open Selector.Relay

theorem Band.dispatch (h : Band x j m) (l : i+1<j) (t n : Nat) :
    let p := Selector.Relay.state x (j+↑m) i t n
    let u := Selector.Relay.wait x (j+↑m) i t n
    Selector.Relay.output x (j+↑m) i t (n+1)=
      (p.d ^^ Selector.Relay.offset u p.s p.a ^^ (Selector.Relay.address x (j+↑m) i t n && p.b)) := by
  dsimp only
  rw [Selector.Relay.address,←Selector.Relay.formula]
  rw [Selector.Relay.output,Selector.Relay.state,Selector.Relay.port,Selector.Relay.siteNext,Selector.Relay.dateNext]
  exact Selector.Relay.gate (h.due (i:=Selector.Relay.site i n) (by unfold Selector.Relay.site;omega)
    (Selector.Relay.date x (j+↑m) i t n))

end Router

end Rule30.Succinct.Charge.Check.Switching
