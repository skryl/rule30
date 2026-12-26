import Rule30.SuccinctBalanceCheckSequence

/-! Install any program strip on the dot product counter with a 53-site western cutoff and fixed exteriors. -/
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

def payload (p : Nat) (v : Pairs) :=
  Runner.Product.install (Runner.Product.pairOps v)
    (Runner.Product.Checker.source (Dial.prepared p.testBit))
def whole (p : Nat) (w : List Bool) (v : Pairs) :=
  Wall.startFrom (span w.length) (payload p v) (slots w)
def board (p : Nat) (w : List Bool) (v : Pairs) : Row :=
  fun i => if i< -↑(ray v.length)-52 then false else whole p w v i

theorem ends (p : Nat) (w : List Bool) (v : Pairs) :
    (∀i : Int,i< -↑(ray v.length)-52 → board p w v i=false) ∧
    (∀i : Int,19+↑(715*(w.length+6):Nat)≤i → board p w v i=Wall.eastern 0 i) ∧
    ∀i,Wall.eastern 0 (i+35)=Wall.eastern 0 i := by
  refine ⟨fun i h => by rw [board,if_pos h],?_,Wall.rightPeriod 0⟩
  intro i l
  obtain ⟨s,_,e,q⟩ := size w
  rw [board,if_neg (by omega),whole,Wall.rightFrom (j:=0) _ _ (by omega) i (by omega)]
  unfold Wall.eastern
  rw [show (i-↑(715*span w.length:Nat)+1)%35=(i-↑(715*0:Nat)+1)%35 by omega]

theorem arriveHere (p : Nat) (w : List Bool) (v : Pairs) :
    let y := Ruler.frame (whole p w v) (stamp w.length v.length)
    let n := ray v.length
    Output y n (w.count true+dot v) ∧
      Rearm.West y n=Dial.prepared p.testBit := by
  have s := size w
  have u := Wall.launchFrom (L:=span w.length) (j:=0) (payload p v) (slots w) (by omega)
  rw [Nat.mul_zero,Nat.zero_add,s.2.1] at u
  obtain ⟨_,q⟩ := Runner.Product.update (u:=Runner.Product.pairOps v)
    (s:=Runner.Product.Checker.source (Dial.prepared p.testBit)) u
  have d : w.count true+Runner.cost (Runner.Product.pairOps v) true=w.count true+dot v :=
    Runner.Product.action v _
  rw [d] at q
  have z := Runner.Product.Checker.convert q
  rw [←Ruler.add,←Ruler.add,(dimensions v).1,(dimensions v).2,
    show Wall.boot (span w.length)+(2181+2636*v.length+976)=stamp w.length v.length
      by unfold stamp Wall.boot;omega,
    show 2+(3037+3533*v.length)+2019=ray v.length by unfold ray;omega] at z
  exact z

theorem actual (p : Nat) (w : List Bool) (v : Pairs) :
    Faithful (board p w v) (ray v.length) (stamp w.length v.length+453) p
      (decide (w.count true+dot v≠0)) := by
  obtain ⟨u,g⟩ := arriveHere p w v
  have h := accurate u (contents u (by unfold ray;omega) g)
  intro f i a e
  have z := h f i a e
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at e
  have l := e.1.2.2
  have c (x : Row) (s : Nat) : right x s=Ruler.frame x s := by unfold right;rfl
  rw [c,←Ruler.add,←Nat.add_assoc] at z
  rw [c]
  refine Eq.trans (Ruler.same (a:= -↑(ray v.length)-52)
    (x:=board p w v) (y:=whole p w v) ?_ _ _ (by omega)) z
  intro j m
  rw [board,if_neg (by omega)]

end Router.Series

end Rule30.Succinct.Charge.Check.Switching
