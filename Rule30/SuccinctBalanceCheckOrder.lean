import Rule30.SuccinctBalanceCheckWindow

/-! A computed zero condition exchanges the order of two reads, then gates a write by the first read. -/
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
variable {x : Row} {r : Machine} {n k : Nat}

def observe (x : Row) (t n d i : Nat) := Ruler.frame x (t+d) (-↑n-↑i)

/-- The first three outputs precede the earliest possible pulse. The next two
are opposite polarities of a pair of reads from the same cell in the moving frame. -/
structure Result (a : Nat → Nat → Bool) (r : Machine) (k : Nat) : Prop where
  address : a 0 33=r.address
  product : a 193 35=r.source
  access : a 277 36=(r.w ^^ Selector.select (r.g && r.z) r.u r.v)
  first : a 477 34= !(r.u ^^ if k=0 then r.z else r.g)
  second : a 479 34=(r.u ^^ if k=0 then r.g else r.z)
  branch : a 479 33=((r.g ^^ r.z) ^^ decide (k≠0))
  write : a 481 35= !(r.v ^^ (decide (k≠0) && !a 477 34))

theorem execute (h : Panel x n k r) : Result (observe x 0 n) r k := by
  have g := correct r
  simp only [satisfies,Bool.and_eq_true] at g
  have c := Machine.forever (ready r) 0
  rw [initial] at c
  have p (t i : Nat) (l : t≤277) :
      observe x 0 n t i=Drive.cell (program r) (1+t) (-2-↑i) := by
    have e := (earliest k).1
    rw [observe,Nat.zero_add,same,show (-↑n:Int)-↑i= -↑n+2+(-2-↑i) by omega]
    rw [show Ruler.frame x t=right x t by unfold right;rfl]
    exact panelHistory (t:=t) h (by omega) (-2-↑i) (by omega)
  have a := out h g.1.1.1 (by decide) (by decide) (by decide)
  have b := out h g.1.1.2 (by decide) (by decide) (by decide)
  have v := out h g.1.2 (by decide) (by decide) (by decide)
  have z := out h g.2 (by decide) (by decide) (by decide)
  refine ⟨(p 0 33 (by decide)).trans c.form,(p 193 35 (by decide)).trans c.toffoli,
    (p 277 36 (by decide)).trans c.nonlinear,?_,?_,?_,?_⟩
  all_goals
    unfold right at *
    simp only [observe,Nat.zero_add,Ruler.frame]
    by_cases d : k=0 <;> simp [d] at a b v z ⊢
  all_goals first | exact a | exact b | exact z | exact v |
    (rw [a,v];cases r.g <;> cases r.u <;> cases r.v <;> decide)

end Router

end Rule30.Succinct.Charge.Check.Switching
