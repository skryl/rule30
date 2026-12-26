import Rule30.SuccinctBalanceCheckDisjoint

/-! Locate the disjoint input wires in the initial row of the full moving program. -/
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


/-- The two variable intervals in each stride are disjoint. Indices
are counted west from site −2, the first cell of the supply. -/
def Separate (v z : Pairs) (i : Nat) :=
  (∀j : Nat, 2838+3533*j≤i → i<3601+3533*j → v[j]?.map Prod.fst=z[j]?.map Prod.fst) ∧
  (∀j : Nat, 4364+3533*j≤i → i<5127+3533*j → v[j]?.map Prod.snd=z[j]?.map Prod.snd)

attribute [local irreducible] Rearm.preload Rings.Pilot.setup Rings.Pilot.Logic.apply

theorem isolate (L : Nat) (v z : Pairs) (s : RingScan.Tape) (i : Nat)
    (e : v.length=z.length) (h : Separate v z i) :
    Wall.supplyAt L (Product.install (Product.pairOps v) s) i=
    Wall.supplyAt L (Product.install (Product.pairOps z) s) i := by
  let f := 23+5*L
  let g := Wall.boot L
  let body (l : Pairs) := Feedback.load (Product.ops l) (Feedback.close s)
  have e0 : (f+g)%29=0 := by unfold f g Wall.boot;omega
  simp only [Wall.supplyAt,Product.install,Product.pairOps,Feedback.load,Feedback.cell]
  change clocked f g (Rings.Pilot.setup true (Rings.Pilot.Logic.apply false (body v))) i=
    clocked f g (Rings.Pilot.setup true (Rings.Pilot.Logic.apply false (body z))) i
  by_cases y : i<2075
  · exact outer _ _ _ _ _ y
  have d : liveCell (5+(10+f)) (g+976+488) false (body v) (i-2075)=
      liveCell (5+(10+f)) (g+976+488) false (body z) (i-2075) := by
    apply writeLaw (by omega) _ _ (fun _ => rfl)
    intro _
    refine localPair (a:=7+(5+(10+f))) (k:=g+976+488+573) (i:=i-2075-763)
      (by omega) e ?_ (Feedback.close s)
    constructor
    · intro j a b;exact h.1 j (by omega) (by omega)
    intro j a b;exact h.2 j (by omega) (by omega)
  unfold liveCell at d
  rw [←Dial.FourBit.Port.front e0,←Dial.FourBit.Port.front e0,drop,drop,
    Nat.add_sub_of_le (by omega)] at d
  exact d

theorem pins (w : List Bool) (v z : Pairs) (ops : List Relay.Table) (i : Int)
    (e : v.length=z.length) (h : Separate v z (-i-2).toNat) :
    seed w v ops i=seed w z ops i := by
  rw [seed,seed,board,board,base,base,e]
  split
  · rfl
  simp only [Scroll.line,socket,Wall.startFrom]
  split
  · exact isolate (span w.length) v z (Product.Checker.source
      (Dial.prepared (RingScan.scan (header (tape (select ops)) false)))) (-i-2).toNat e h
  rfl

end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
