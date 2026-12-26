import Rule30.SuccinctBalanceCheckFour
import Rule30.ComplexityStrideScript

/-! Four ticks, six command bits and a reusable two-cell state implement any unary Boolean table, with arbitrary background on the east. -/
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


def opA (q : Relay.Table) : Script.Letter := ⟨true,q.lo ^^ q.hi,q.lo && !q.hi,rfl⟩
def opB (q : Relay.Table) : Script.Letter := ⟨true,q.lo && q.hi,false,rfl⟩

def command (u : Nat → Relay.Table) : Script.Stream := fun j =>
  if j%2=0 then opA (u (j/2)) else opB (u (j/2))

def state (x : Row) (a : Int) (s d : Bool) := x a=s ∧ x (a-1)=d
def inputs (x : Row) (a : Int) (q : Script.Letter) :=
  x (a-2)=q.b ∧ x (a-3)=q.c ∧ x (a-4)=q.d

variable {x : Row} {a : Int} {s d : Bool} {q : Relay.Table}

theorem firstHalf (h : state x a s false) (g : inputs x a (opA q)) :
    state (run x 2) (a-1) (q.lo ^^ q.hi) ((q.lo ^^ q.hi) && (s ^^ q.lo)) := by
  have e := Complexity.Stride.pair x a 0
  have f := Complexity.Stride.pair x a 1
  change run x 2 (a-1-0)=Complexity.Stride.next (x (a-0+1)) (x (a-0))
    (x (a-1)) (x (a-2)) (x (a-3)) at e
  change run x 2 (a-1-1)=Complexity.Stride.next (x (a-1+1)) (x (a-1))
    (x (a-2)) (x (a-3)) (x (a-4)) at f
  rw [Int.sub_zero,Int.sub_zero,h.1,h.2,g.1,g.2.1] at e
  rw [Int.sub_add_cancel,h.1,h.2,g.1,g.2.1,g.2.2] at f
  rw [state,e,f]
  obtain ⟨l,r⟩ := q
  generalize x (a+1)=b
  cases b <;> cases s <;> cases l <;> cases r <;> decide

theorem secondHalf (h : state x a (q.lo ^^ q.hi) ((q.lo ^^ q.hi) && (s ^^ q.lo)))
    (g : inputs x a (opB q)) :
    state (run x 2) (a-1) (Relay.applyBit q s) false := by
  have e := Complexity.Stride.pair x a 0
  have f := Complexity.Stride.pair x a 1
  change run x 2 (a-1-0)=Complexity.Stride.next (x (a-0+1)) (x (a-0))
    (x (a-1)) (x (a-2)) (x (a-3)) at e
  change run x 2 (a-1-1)=Complexity.Stride.next (x (a-1+1)) (x (a-1))
    (x (a-2)) (x (a-3)) (x (a-4)) at f
  rw [Int.sub_zero,Int.sub_zero,h.1,h.2,g.1,g.2.1] at e
  rw [Int.sub_add_cancel,h.1,h.2,g.1,g.2.1,g.2.2] at f
  rw [state,e,f]
  obtain ⟨l,r⟩ := q
  generalize x (a+1)=b
  cases b <;> cases s <;> cases l <;> cases r <;> decide

end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
