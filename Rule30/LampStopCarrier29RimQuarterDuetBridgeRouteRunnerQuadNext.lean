import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadGate

/-! A chain of further executions on the same trajectory.
The second alarm drives a real charge. Its single-site causal diagnostic
changes the recovered count at every later quartet boundary. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3300
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
variable {x : Row} {v : Plan} {n i j t : Nat} {b : Bool} {w : List Bool}

theorem again (h : Machine x n 0 (feed v i)) (j : Nat) :
    Machine (frame x (21618*j)) (n+29332*j) 0 (feed v (i+j)) := by
  have y := forward h j
  have a := y.live
  rw [show 29*(0+2*j)=29*(2*j)+29*0 by omega] at a
  rw [show 21618*j=21560*j+29*(2*j) by omega,Ruler.add]
  exact Rearm.common y.space a (by rw [fixedPeriods (fixed _ _)];exact y.west)

theorem active (h : Tile.first (row v w b) t) (j : Nat) :
    Machine (frame (row v w b) (t-1019+21618*j))
      (t-1023+29332*j) 0 (feed v (count w+j)) := by
  obtain ⟨rfl,rfl⟩ := (exactly v w b t).mp h
  rw [show whenZero w-1019=6+29332*count w by unfold whenZero;omega,
    show whenZero w-1023=ray w by unfold ray whenZero;omega,Ruler.add]
  exact again (reached v w) j

/-- The initial event suffices for every subsequent observation.
No externally supplied address or new intervention is needed. -/
theorem stream (h : Tile.first (row v w b) t) (j : Nat) :
    let z := row v w b
    let base := t+21618*j
    let shift := (7714:Int)*j
    let bit := nor (v (count w+j)).1 (v (count w+j)).2
    run z (base+8127) (-3309-shift)=bit ∧
    run z (base+10780) (-4355-shift)=bit ∧
    run z (base+14090) (-5442-shift)=bit := by
  obtain ⟨_,_,u,m⟩ := added (active h j)
  obtain ⟨f,_,g,_⟩ := tested m
  have z := And.intro u (And.intro f g)
  have l : 1025≤t := by
    rw [((exactly _ _ _ _).mp h).2]
    unfold whenZero
    omega
  unfold flag nand both at z
  simp only [Nat.mul_zero,Nat.add_zero,←Ruler.add] at z
  simp only [Ruler.frame] at z
  rw [show t-1019+21618*j+5390+3756=t+21618*j+8127 by omega,
    show t-1019+21618*j+10780+1019=t+21618*j+10780 by omega,
    show t-1019+21618*j+10780+4329=t+21618*j+14090 by omega,
    show (1:Int)-↑(t-1023+29332*j+7333+5127:Nat)+↑(t+21618*j+8127:Nat)=
      -3309-7714*↑j by omega,
    show (-↑(t-1023+29332*j+14666+1492:Nat):Int)+↑(t+21618*j+10780:Nat)=
      -4355-7714*↑j by omega,
    show (1:Int)-↑(t-1023+29332*j+14666+5890:Nat)+↑(t+21618*j+14090:Nat)=
      -5442-7714*↑j by omega] at z
  exact z

def diagnostic (x : Row) (t : Nat) (e : Bool) :=
  Tile.tap (frame x (t+9761)) (t-1023+14666) 0 e

theorem single (x : Row) (t : Nat) (l : 1025≤t) (e : Bool) (i : Int) :
    diagnostic x t e i=
      (if e=true ∧ i+↑(t+10780:Nat)= -4355 then !(frame x (t+10780) i)
       else frame x (t+10780) i) := by
  unfold diagnostic Tile.tap Pilot.flip
  rw [←Ruler.add,show t+9761+(1019+29*0)=t+10780 by omega]
  have z : i= -↑(t-1023+14666+1430+62:Nat) ↔ i+↑(t+10780:Nat)= -4355 := by omega
  cases e
  · rw [if_neg (by decide),if_neg (by simp)]
  · rw [if_pos rfl]
    simp only [true_and,z]

theorem cause (h : Tile.first (row v w b) t) (g : signal (run (row v w b) (t+10780)))
    (e : Bool) (j : Nat) :
    Machine (frame (diagnostic (row v w b) t e) (9761+21560*j))
      (t-1023+29332+29332*j) ((!e).toNat+1+2*j) (feed v (count w+1+j)) := by
  have c := (output h).2.2.2.2.1.mp g
  have d : (v (count w)).1=false ∧ (v (count w)).2=false := by
    cases a : (v (count w)).1 <;> cases u : (v (count w)).2 <;> simp [nor,a,u] at c ⊢
  obtain ⟨rfl,rfl⟩ := (exactly _ _ _ _).mp h
  have y := (added (reached v w)).2.2.2
  rw [third,d.1,d.2,←Ruler.add,
    show 6+29332*count w+10780=whenZero w+9761 by unfold whenZero;omega,
    show ray w=whenZero w-1023 by unfold ray whenZero;omega] at y
  have m := tapped (p:=true) (q:=true) (s:=cell true (feed v (count w+1))) y e
  have r := forward (cellStep m) j
  rw [←Ruler.add,←Ruler.add,Nat.add_assoc (whenZero w-1023),
    Nat.add_assoc (whenZero w-1023),Bool.and_true,Bool.and_true,Bool.toNat_true,←Nat.add_assoc 4371] at r
  exact r

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
