import Rule30.SuccinctBalanceCheckSwitch

/-! The changed register and its neighbor immediately enter the next write. The fifth register differs from the ordinary continuation exactly for a zero word with both live Z and V low. -/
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

def mask (r : Machine) (z : Bool) := nextV r z || nextU r z
def after (r : Machine) (z : Bool) := backing r ^^ mask r z

theorem difference (r : Machine) :
    mask r true=(mask r false ^^ (!r.z && !r.v)) := by
  rcases r with ⟨g,z,u,v,w⟩
  decide +revert

theorem effect (r : Machine) (z : Bool) :
    after r z=(after r false ^^ (z && !r.z && !r.v)) := by
  cases z
  · simp
  rw [after,difference,after,Bool.xor_assoc,Bool.true_and]

variable {y : Row} {v : Selector.State}

theorem act (h : Ready y v) (w : List Bool) :
    let x := mounted y w
    let t := time w.length+26
    let r := current y w.length
    let z := trigger w
    right x t (-2056)=(r.v ^^ (r.g && if z then r.z else r.u)) ∧
    right x t (-2055)=nextU r z ∧ right x t (-2054)=nextZ r z ∧
    right x t (-2057)=backing r ∧ right x (t+1) (-2057)=after r z := by
  have u := used h w 2 (by decide)
  have f := used h w 1 (by decide)
  have b := used h w 0 (by decide)
  refine ⟨f,u,used h w 3 (by decide),b,?_⟩
  change right _ _ (-2057)=_ at b
  change right _ _ (-2057+1)=_ at f
  change right _ _ (-2057+2)=_ at u
  rw [advance,b,f,u]
  rfl

theorem nextWrite (h : Ready y v) (w : List Bool) :
    let t := time w.length+26
    let r := current y w.length
    run (mounted y w) (t+1) (-2057+↑(t+1:Nat))=
      (after r false ^^ (trigger w && !r.z && !r.v)) := by
  have f := (act h w).2.2.2.2
  rw [effect] at f
  unfold right at f
  exact f

end Rule30.Succinct.Charge.Check.Switching
