import Rule30.SuccinctBalanceCheckMoving

/-! From any input words and finite table list recover the true physical argument and result at every instruction, four ticks and two sites apart. -/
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

def select (v : List Relay.Table) (j : Nat) := (v[j]?).getD ⟨false,false⟩
def seed (w : List Bool) (v : Pairs) (ops : List Relay.Table) :=
  board w v (select ops) ops.length

def tick (m k j : Nat) := first m k+4*j
def site (m k j : Nat) := (↑(first m k):Int)-↑(ray k)-2*↑j

theorem locate (x : Row) (m k j : Nat) (d : Int) :
    run x (tick m k j) (site m k j-d)=
    run (Ruler.frame x (first m k)) (4*j) (-↑(ray k)-↑(2*j:Nat)-d) := by
  have h := congrFun (Ruler.add x (first m k) (4*j)) (-↑(ray k)-↑(6*j:Nat)-d)
  change run x (first m k+4*j) (-↑(ray k)-↑(6*j:Nat)-d+↑(first m k+4*j:Nat))=
    run (Ruler.frame x (first m k)) (4*j) (-↑(ray k)-↑(6*j:Nat)-d+↑(4*j:Nat)) at h
  rw [tick,show site m k j-d= -↑(ray k)-↑(6*j:Nat)-d+↑(first m k+4*j:Nat)
    by unfold site;omega,h]
  rw [show (-↑(ray k):Int)-↑(6*j:Nat)-d+↑(4*j:Nat)= -↑(ray k)-↑(2*j:Nat)-d by omega]

theorem execute (w : List Bool) (v : Pairs) (ops : List Relay.Table) (j : Nat)
    (l : j≤ops.length) :
    let x := seed w v ops
    let t := tick w.length v.length j
    let i := site w.length v.length j
    run x t i=value (select ops) (Series.inputBit w v) j ∧ run x t (i-1)=false := by
  obtain ⟨h,g⟩ := loaded w v (select ops) ops.length
  have r := program h g l
  have d := locate (seed w v ops) w.length v.length j 0
  rw [Int.sub_zero,Int.sub_zero] at d
  exact ⟨d.trans r.1,(locate _ _ _ _ 1).trans r.2⟩

theorem reads (w : List Bool) (v : Pairs) (ops : List Relay.Table) (j : Nat)
    (l : j<ops.length) :
    let x := seed w v ops
    let atTime := fun r => run x (tick w.length v.length r) (site w.length v.length r)
    atTime (j+1)=Relay.applyBit ops[j] (atTime j) := by
  dsimp only
  rw [(execute _ _ _ _ (by omega)).1,(execute _ _ _ j (by omega)).1,value]
  simp [select,List.getElem?_eq_getElem l]

end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
