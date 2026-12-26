import Rule30.SuccinctBalanceCheckDot

/-! Launch two operand families and an independent panel on a finite patch. The tails and absolute phase never depend on the operands. -/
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

def span (m : Nat) := m+(7-m%7)%7
def slots (w : List Bool) := w++List.replicate ((7-w.length%7)%7) false
def ray (s : Nat) := 5058+3533*s
def stamp (m s : Nat) := 3163+488*span m+2636*s
def raw (r : Machine) (w : List Bool) (v : Pairs) :=
  Wall.startFrom (span w.length) (stock r v) (slots w)
def row (r : Machine) (w : List Bool) (v : Pairs) : Row :=
  fun i => if i< -↑(ray v.length)-36 then false else raw r w v i

theorem size (w : List Bool) :
    (slots w).length=span w.length ∧ (slots w).count true=w.count true ∧
    (slots w).length≤w.length+6 ∧ (span w.length)%7=0 := by
  simp [slots,span,List.count_append,List.count_replicate]
  omega

theorem extent (r : Machine) (w : List Bool) (v : Pairs) :
    (∀i : Int,i< -↑(ray v.length)-36 → row r w v i=false) ∧
    (∀i : Int,19+↑(715*(w.length+6):Nat)≤i → row r w v i=Wall.eastern 0 i) ∧
    ∀i,Wall.eastern 0 (i+35)=Wall.eastern 0 i := by
  refine ⟨fun i h => by rw [row,if_pos h],?_,Wall.rightPeriod 0⟩
  intro i l
  obtain ⟨s,_,e,p⟩ := size w
  rw [row,if_neg (by omega),raw,Wall.rightFrom (j:=0) _ _ (by omega) i (by omega)]
  unfold Wall.eastern
  rw [show (i-↑(715*span w.length:Nat)+1)%35=(i-↑(715*0:Nat)+1)%35 by omega]

theorem launch (r : Machine) (w : List Bool) (v : Pairs) :
    let x := raw r w v
    let b := Wall.boot (span w.length)
    (∀j≤w.count true,Ruler.frame x (b+(1019+29*j)) (-1494)=decide (j=w.count true)) ∧
    Panel (Ruler.frame x (stamp w.length v.length)) (ray v.length)
      (w.count true+Product.dot v) r := by
  have s := size w
  have u := Wall.launchFrom (L:=span w.length) (j:=0) (stock r v) (slots w) (by omega)
  rw [Nat.mul_zero,Nat.zero_add,s.2.1] at u
  obtain ⟨p,q⟩ := arrive u
  rw [←Ruler.add,show Wall.boot (span w.length)+(3157+2636*v.length)=
    stamp w.length v.length by unfold Wall.boot stamp;omega] at q
  refine ⟨?_,q⟩
  intro j e
  rw [Ruler.add]
  exact p j e

end Router

end Rule30.Succinct.Charge.Check.Switching
