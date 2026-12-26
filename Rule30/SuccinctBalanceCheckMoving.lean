import Rule30.SuccinctBalanceCheckSocket

/-! Load any finite list of operations and the computed selector on one row using six additional initial sites per operation. -/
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

def base (v : Pairs) (m : Nat) := (-↑(ray v.length):Int)-1-↑(6*m:Nat)
def board (w : List Bool) (v : Pairs) (u : Nat → Relay.Table) (m : Nat) : Row := fun i =>
  if i<base v m then false else line (tape u) w (Runner.Product.pairOps v) i

theorem bounds (w : List Bool) (v : Pairs) (u : Nat → Relay.Table) (m : Nat) :
    (∀i : Int,i<base v m → board w v u m i=false) ∧
    (∀i : Int,19+↑(715*(w.length+6):Nat)≤i → board w v u m i=Wall.eastern 0 i) ∧
    ∀i,Wall.eastern 0 (i+35)=Wall.eastern 0 i := by
  refine ⟨fun i h => by rw [board,if_pos h],?_,Wall.rightPeriod 0⟩
  intro i l
  obtain ⟨s,_,e,q⟩ := size w
  rw [board,if_neg (by unfold base;omega),line,Wall.rightFrom (j:=0) _ _ (by omega) i (by omega)]
  unfold Wall.eastern
  rw [show (i-↑(715*span w.length:Nat)+1)%35=(i-↑(715*0:Nat)+1)%35 by omega]

theorem loaded (w : List Bool) (v : Pairs) (u : Nat → Relay.Table) (m : Nat) :
    let y := Ruler.frame (board w v u m) (first w.length v.length)
    let a := (-↑(ray v.length):Int)
    state y a (Series.inputBit w v) false ∧ Script.First y (a-2) (tape u) (6*m) := by
  have atSite (i : Nat) (l : i<6*m+2) :
      Ruler.frame (board w v u m) (first w.length v.length) (-↑(ray v.length)-↑i)=
      header (tape u) (Series.inputBit w v) i := by
    rw [show (-↑(ray v.length):Int)-↑i= -↑(ray v.length+i:Nat) by omega]
    refine Eq.trans (Ruler.same (x:=board w v u m)
      (y:=line (tape u) w (Runner.Product.pairOps v)) (a:=base v m)
      ?_ _ _ (by unfold base;omega)) (congrFun (launchDot (tape u) w v) i)
    intro j h
    rw [board,if_neg (by omega)]
  dsimp only
  refine ⟨⟨?_,atSite 1 (by omega)⟩,?_⟩
  · simpa [header] using atSite 0 (by omega)
  intro i h
  rw [show (-↑(ray v.length):Int)-2-↑i= -↑(ray v.length)-↑(i+2:Nat) by omega]
  exact atSite (i+2) (by omega)

end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
