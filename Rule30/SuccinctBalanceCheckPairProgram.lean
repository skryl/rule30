import Rule30.SuccinctBalanceCheckPairChain

/-! Every prefix of any finite binary gate program reads the same two physical registers on a single orbit. -/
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
open Runner
open Dial.FourBit.Port
open ForwardLoom.Bobbin.Relay.Shadow.Control (drop)
set_option maxHeartbeats 7200000


namespace PairGate

def strip (b : Bool) (z : Program) : RingScan.Tape := fun i =>
  if i<4 then (pairCode false b).testBit (i+2)
  else Script.sheet (stream (code z)) 0 (i-4)

def boundary (k : Nat) (z : Program) :=
  (-↑(ray k):Int)-5-↑(3*(code z).length:Nat)
def rowAt (w : List Bool) (v : Pairs) (b : Bool) (z : Program) : Row := fun i =>
  if i<boundary v.length z then false
  else Scroll.line (strip b z) w (Runner.Product.pairOps v) i

theorem edges (w : List Bool) (v : Pairs) (b : Bool) (z : Program) :
    (∀i : Int,i<boundary v.length z → rowAt w v b z i=false) ∧
    (∀i : Int,19+↑(715*(w.length+6):Nat)≤i → rowAt w v b z i=Wall.eastern 0 i) ∧
    ∀i,Wall.eastern 0 (i+35)=Wall.eastern 0 i := by
  refine ⟨fun i h => by rw [rowAt,if_pos h],?_,Wall.rightPeriod 0⟩
  intro i l
  obtain ⟨s,_,e,q⟩ := size w
  rw [rowAt,if_neg (by unfold boundary;omega),Scroll.line,
    Wall.rightFrom (j:=0) _ _ (by omega) i (by omega)]
  unfold Wall.eastern
  rw [show (i-↑(715*span w.length:Nat)+1)%35=(i-↑(715*0:Nat)+1)%35 by omega]

theorem startBits (a b : Bool) (z : Program) (i : Nat) (l : i<6) :
    header (strip b z) a i=(pairCode a b).testBit i := by
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> rfl

theorem prepare (w : List Bool) (v : Pairs) (b : Bool) (z : Program) :
    let y := run (rowAt w v b z) (first w.length v.length)
    let u := location w.length v.length
    Script.First y u (pairCode (Series.inputBit w v) b).testBit 6 ∧
    feeds y u (code z) := by
  have h (i : Nat) (l : i<6+3*(code z).length) :
      run (rowAt w v b z) (first w.length v.length) (location w.length v.length-↑i)=
      header (strip b z) (Series.inputBit w v) i := by
    have e := Ruler.same (x:=rowAt w v b z)
      (y:=Scroll.line (strip b z) w (Runner.Product.pairOps v)) (a:=boundary v.length z)
      (fun j r => by rw [rowAt,if_neg (by omega)]) (first w.length v.length)
      (-↑(ray v.length+i:Nat)) (by unfold boundary;omega)
    rw [location,show (↑(first w.length v.length):Int)-↑(ray v.length)-↑i=
      -↑(ray v.length+i:Nat)+↑(first w.length v.length) by omega]
    exact e.trans (congrFun (launchDot (strip b z) w v) i)
  dsimp only
  refine ⟨fun i l => (h i (by omega)).trans (startBits _ _ _ _ l),?_⟩
  apply gives _ (program false b z).1
  intro i l
  rw [show location w.length v.length-6-↑i=location w.length v.length-↑(i+4+2:Nat) by omega,
    h _ (by omega),header,strip,if_neg (by omega),Nat.add_sub_cancel]

theorem execute (w : List Bool) (v : Pairs) (b : Bool) (p q : Program) :
    let x := rowAt w v b (p++q)
    let n := (code p).length
    let t := first w.length v.length+2*n
    let i := location w.length v.length-↑n
    let result := eval (Series.inputBit w v) b p
    Script.First (run x t) i (pairCode result.1 result.2).testBit 6 := by
  obtain ⟨s,r⟩ := prepare w v b (p++q)
  dsimp only
  rw [run_add]
  apply steps s (program _ _ p).2
  rw [show code (p++q)=code p++code q by simp [code]] at r
  intro i l
  have e := r i (by simp;omega)
  rw [List.getElem_append_left l] at e
  exact e

end PairGate
end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
