import Rule30.SuccinctBalanceCheckUnaryRun

/-! A computed zero versus nonzero exchanges the first bit of a moving register and leaves every following bit unchanged. -/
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
namespace Router.Scroll
open Selector
open Rule30.Complexity.Stride
open Rings.Pilot.Route.Runner.Product (Pairs dot)

open LampStop.Carrier29 hiding start
open Rule30.RingScan.Carry
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)

def change (b : Bool) := if b then warm else cold
def header (s : RingScan.Tape) (b : Bool) : RingScan.Tape
  | 0 => b
  | 1 => false
  | i+2 => s i

theorem sign {x : Row} {k n : Nat} (h : Output x n k) :
    Shows (Ruler.frame x 453) n [change (decide (k≠0))] := by
  intro i l
  rw [List.length_singleton] at l
  have a : i=0 := by omega
  subst i
  by_cases d : k=0
  · subst k
    have e := h.active
    rw [show Rings.Pilot.Route.Runner.Product.Checker.date 0=453 by decide] at e
    exact e 0 (by decide)
  rw [Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
  have l := (earliest k).2 d
  have u := h.quiet 453 (by omega)
  rw [Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.trit] at u
  rw [u,decide_eq_true d]
  rfl

theorem changed (b : Bool) (s : RingScan.Tape) :
    ForwardLoom.Bobbin.Relay.Rail.fill (change b) (RingScan.scan (header s false))=header s b := by
  funext i
  have g := congrFun (RingScan.invert (header s false)) i
  match i with
  | 0 =>
    rw [RingScan.push,header] at g
    rw [ForwardLoom.Bobbin.Relay.Rail.fill,g,header]
    cases b <;> rfl
  | 1 =>
    rw [RingScan.push] at g
    cases b <;> exact g
  | i+2 => exact g

theorem enter {x : Row} {k n : Nat} (h : Output x n k) (e : 2≤n)
    (s : RingScan.Tape) (g : Rearm.West x n=Dial.prepared (RingScan.scan (header s false))) :
    Rearm.West (Ruler.frame x 454) n=header s (decide (k≠0)) := by
  have a := (earliest k).1
  have u := Rearm.release e (h.drive (t:=0) (r:=453) (by decide) (by omega))
    (s:=RingScan.scan (header s false)) (by rw [Ruler.origin];exact g)
  rw [Ruler.origin,show (wave 453).length=453 by simp [wave]] at u
  have y := Rearm.move e (sign h)
  rw [←Ruler.add,u] at y
  exact y.trans (changed _ _)

end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
