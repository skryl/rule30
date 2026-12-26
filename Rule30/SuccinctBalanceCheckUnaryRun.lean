import Rule30.SuccinctBalanceCheckUnary

/-! An arbitrary finite list of tables with a common command field for both input bits. Each physical output becomes the next input. -/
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


def value (u : Nat → Relay.Table) (s : Bool) : Nat → Bool
  | 0 => s
  | j+1 => Relay.applyBit (u j) (value u s j)

def tape (u : Nat → Relay.Table) := Script.sheet (command u) 0

variable {x : Row} {a : Int} {m j : Nat} {s : Bool} {u : Nat → Relay.Table}

theorem feed (p : Script.First x (a-2) (tape u) (6*m)) (l : j<2*m) :
    inputs (run x (2*j)) (a-↑j) (command u j) := by
  rw [show 6*m=3*(2*m) by omega] at p
  obtain ⟨g,b,c⟩ := Script.labels (s:=command u) p l
  rw [inputs,show a-↑j-2=a-2-↑j by omega,show a-↑j-3=a-2-↑j-1 by omega,
    show a-↑j-4=a-2-↑j-2 by omega]
  exact ⟨g,b,c⟩

theorem program (h : state x a s false) (p : Script.First x (a-2) (tape u) (6*m))
    (l : j≤m) : state (run x (4*j)) (a-↑(2*j:Nat)) (value u s j) false := by
  induction j with
  | zero => simpa [value,run]
  | succ j ih =>
    have e := feed (j:=2*j) p (by omega)
    have f := feed (j:=2*j+1) p (by omega)
    rw [command,if_pos (by omega),show 2*j/2=j by omega,show 2*(2*j)=4*j by omega] at e
    rw [command,if_neg (by omega),show (2*j+1)/2=j by omega,
        show 2*(2*j+1)=4*j+2 by omega,run_add,show a-↑(2*j+1:Nat)=a-↑(2*j:Nat)-1 by omega] at f
    have g := secondHalf (firstHalf (ih (by omega)) e) f
    rw [←run_add,←run_add,show 4*j+2+2=4*(j+1) by omega,
      show a-↑(2*j:Nat)-1-1=a-↑(2*(j+1):Nat) by omega] at g
    exact g

end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
