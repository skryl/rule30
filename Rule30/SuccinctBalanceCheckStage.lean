import Rule30.SuccinctBalanceCheckTrace

/-! Verify both entries of an instruction from the live operands and the first falling guard. The selector is excluded from decoding. -/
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
namespace Router.Series
open Rings.Pilot.Route hiding right
open Runner.Product (Pairs dot)
open Selector
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open LampStop.Carrier29 hiding start

def table (j : Nat) : Relay.Table := ⟨j.testBit 1,j.testBit 0⟩

def pin (p : Nat) (b : Bool) (f i : Nat) := (read p b f i).1
def known (p : Nat) (b : Bool) (f i : Nat) := check p b f i (pin p b f i)

def interval (p : Nat) (b : Bool) (f i w : Nat) :=
  (List.range (w+1)).all fun d => check p b (f+d) (i-1) (decide (d<w))

def stage (p : Nat) (b : Bool) (f i w j : Nat) :=
  let q := pin p b f
  known p b f (i+1) && known p b f (i+2) && known p b f (i+3) &&
  interval p b f i w &&
    decide (Relay.decode w (q (i+1)) (q (i+2)) (q (i+3))=table j)

variable {x : Row} {n t p f i w j : Nat} {b : Bool}

def fired (x : Row) (a : Int) (s w j : Nat) :=
  let q := Relay.port x a s
  Flow.First x a s w ∧ Relay.decode w q.a q.b q.d=table j

theorem earliestLow (h : Faithful x n t p b) (l : 1≤i) (g : interval p b f i w=true) :
    Flow.First x (-↑n-↑i) (t+f) w := by
  rw [interval,List.all_eq_true] at g
  have u (d : Nat) (a : d≤w) : right x (t+f+d) (-↑n-↑i+1)=decide (d<w) := by
    rw [Nat.add_assoc,show (-↑n:Int)-↑i+1= -↑n-↑(i-1:Nat) by omega]
    exact h _ _ _ (g d (by rw [List.mem_range];omega))
  exact ⟨fun d a => (u d (by omega)).trans (decide_eq_true a),
    (u w (Nat.le_refl _)).trans (decide_eq_false (by omega))⟩

theorem executeStage (h : Faithful x n t p b) (l : 1≤i) (g : stage p b f i w j=true) :
    fired x (-↑n-↑i) (t+f) w j := by
  simp only [stage,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨a,c⟩,d⟩,u⟩,e⟩ := g
  refine ⟨earliestLow h l u,?_⟩
  simp only [Relay.port]
  rw [show (-↑n:Int)-↑i-1= -↑n-↑(i+1:Nat) by omega,h _ _ _ a,
      show (-↑n:Int)-↑i-2= -↑n-↑(i+2:Nat) by omega,h _ _ _ c,
      show (-↑n:Int)-↑i-3= -↑n-↑(i+3:Nat) by omega,h _ _ _ d]
  exact e

theorem fired.step {a : Int} (g : fired x a t w j) :
    right x (t+w+2) (a-3)=Relay.applyBit (table j) (right x t a) := by
  rw [Relay.gate g.1,Relay.choose,g.2];rfl

end Router.Series

end Rule30.Succinct.Charge.Check.Switching
