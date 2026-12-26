import Rule30.SuccinctBalanceCheckFront

/-! Feed any sequence of charged rewrites, including a complete dot product, directly into a moving state and a freely chosen common command field. -/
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

open Rings.Pilot.Route hiding right
open Runner (Op)

def socket (s : RingScan.Tape) (z : List Op) :=
  Runner.Product.install z (Runner.Product.Checker.source
    (Dial.prepared (RingScan.scan (header s false))))

def line (s : RingScan.Tape) (w : List Bool) (z : List Op) :=
  Wall.startFrom (span w.length) (socket s z) (slots w)

def query (m : Nat) (z : List Op) :=
  Wall.boot (span m)+(Runner.Product.time z+976)+454
def origin (z : List Op) := 2+Runner.Product.width z+2019

theorem launchAny (s : RingScan.Tape) (w : List Bool) (z : List Op) :
    let x := line s w z
    let cost := w.count true+Runner.cost z true
    Rearm.West (Ruler.frame x (query w.length z)) (origin z)=
      header s (decide (cost≠0)) := by
  have y := size w
  have u := Wall.launchFrom (L:=span w.length) (j:=0) (socket s z) (slots w) (by omega)
  rw [Nat.mul_zero,Nat.zero_add,y.2.1] at u
  have q := (Runner.Product.update (u:=z)
    (s:=Runner.Product.Checker.source (Dial.prepared (RingScan.scan (header s false)))) u).2
  obtain ⟨r,f⟩ := Runner.Product.Checker.convert q
  have a := enter r (by omega) s f
  rw [←Ruler.add,←Ruler.add,←Ruler.add] at a
  dsimp only [query,origin]
  rw [Nat.add_assoc (Wall.boot _) _ _,Nat.add_assoc]
  exact a

def first (m k : Nat) := stamp m k+454

theorem launchDot (s : RingScan.Tape) (w : List Bool) (v : Pairs) :
    Rearm.West (Ruler.frame (line s w (Runner.Product.pairOps v)) (first w.length v.length))
      (ray v.length)=header s (Series.inputBit w v) := by
  have e : w.count true+Runner.cost (Runner.Product.pairOps v) true=w.count true+dot v :=
    Runner.Product.action v _
  have a := launchAny s w (Runner.Product.pairOps v)
  dsimp only at a
  rw [e,query,origin,(dimensions v).1,(dimensions v).2,
    show Wall.boot (span w.length)+(2181+2636*v.length+976)+454=first w.length v.length
      by unfold first stamp Wall.boot;omega,
    show 2+(3037+3533*v.length)+2019=ray v.length by unfold ray;omega] at a
  exact a

end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
