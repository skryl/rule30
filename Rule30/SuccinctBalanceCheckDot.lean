import Rule30.SuccinctBalanceCheckOrder
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerAdd

/-! An arbitrary list of physical products updates the old count before it reaches the selector. -/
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
open Rings.Pilot.Route
open Runner
open Runner.Product (Pairs)
open LampStop.Carrier29 hiding start

def stock (r : Machine) (v : Pairs) :=
  Product.install (Product.pairOps v) (Product.Checker.source (load (program r)))

theorem dimensions (v : Pairs) :
    Product.width (Product.pairOps v)=3037+3533*v.length ∧
    Product.time (Product.pairOps v)=2181+2636*v.length := by
  have a : Runner.rays (Product.ops v)=3533*v.length ∧ Runner.ticks (Product.ops v)=2636*v.length := by
    induction v with
    | nil => exact ⟨rfl,rfl⟩
    | cons d v ih =>
      rcases d with ⟨p,q⟩
      simp only [Product.ops,Runner.rays,Runner.ticks,Runner.Op.base,Runner.Op.span,
        List.length_cons,ih.1,ih.2]
      omega
  simp only [Product.width,Product.time,Product.pairOps,Runner.rays,Runner.ticks,
    Runner.Op.base,Runner.Op.span,a.1,a.2]
  omega

variable {r : Machine} {x : Row} {n k : Nat} {v : Pairs}

theorem arrive (h : Rearm.Machine x n k (stock r v)) :
    (∀j≤k,Ruler.frame x (1019+29*j) (-↑(n+1492:Nat))=decide (j=k)) ∧
    Panel (Ruler.frame x (3157+2636*v.length)) (n+5056+3533*v.length) (k+Product.dot v) r := by
  obtain ⟨p,q⟩ := Product.update (u:=Product.pairOps v)
    (s:=Product.Checker.source (load (program r))) h
  have d : k+Runner.cost (Product.pairOps v) true=k+Product.dot v := Product.action v k
  rw [d] at q
  have u := Product.Checker.convert q
  rw [←Ruler.add,(dimensions v).1,(dimensions v).2,
    show 2181+2636*v.length+976=3157+2636*v.length by omega,
    show n+(3037+3533*v.length)+2019=n+5056+3533*v.length by omega] at u
  exact ⟨p,by omega,u.1,u.2⟩

end Router

end Rule30.Succinct.Charge.Check.Switching
