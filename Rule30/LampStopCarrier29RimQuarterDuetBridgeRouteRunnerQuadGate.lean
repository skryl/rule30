import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadBoard

/-! First charge, then a second independent charge,
then a physical zero test of their sum. Both the earlier NAND wire
and the later alarm compute NOR. The latter alarm drives the third
instruction, with its own raw output and causal continuation. -/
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
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)

def nor (a b : Bool) := !(a || b)
def third (v : Plan) (i : Nat) :=
  cell (!(v i).1) (cell (!(v i).2) (feed v (i+1)))
def fourth (v : Plan) (i : Nat) := cell (!(v i).2) (feed v (i+1))

variable {x : Row} {v : Plan} {n i k t : Nat} {b : Bool} {w : List Bool}

theorem added (h : Machine x n 0 (feed v i)) :
    let a := (v i).1
    let b := (v i).2
    let y := frame x 5390
    both x n 0=a ∧ both y (n+7333) a.toNat=b ∧
    nand y (n+7333) 0=nor a b ∧
    Machine (frame x 10780) (n+14666) (a.toNat+b.toNat) (third v i) := by
  rw [unfoldFeed,stage,run4] at h
  have f := cellStep h
  rw [Nat.zero_add] at f
  have g := cellStep f
  rw [←Ruler.add,Nat.add_assoc n] at g
  have z := wires (p:=(v i).1) (q:=true) h (Nat.le_refl _)
  have a := wires (p:=(v i).2) (q:=true) f (Nat.le_refl _)
  have c := wires (p:=(v i).2) (q:=true) f (Nat.zero_le _)
  dsimp only
  refine ⟨?_,?_,?_,g⟩
  · rw [z.2.2,z.1,decide_eq_true rfl,Bool.true_and,Bool.and_true]
  · rw [a.2.2,a.1,decide_eq_true rfl,Bool.true_and,Bool.and_true]
  rw [c.2.1,c.1]
  cases (v i).1 <;> cases (v i).2 <;> decide

theorem tested (h : Machine x n ((v i).1.toNat+(v i).2.toNat) (third v i)) :
    let a := (v i).1
    let b := (v i).2
    flag x n 0=nor a b ∧
    (Tile.Mark.present (frame x 1019) (n+1492) ↔ nor a b=true) ∧
    both x n 0=nor a b ∧
    Machine (frame x 5390) (n+7333) (1+b.toNat) (fourth v i) := by
  have y := wires (p:=!(v i).1) (q:=true) h (Nat.zero_le _)
  have f := cellStep h
  have a : (v i).1.toNat+(v i).2.toNat+(!(v i).1).toNat=1+(v i).2.toNat := by
    cases (v i).1 <;> simp <;> omega
  rw [a] at f
  have z := y.1
  rw [show decide (0=(v i).1.toNat+(v i).2.toNat)=nor (v i).1 (v i).2 by
    cases (v i).1 <;> cases (v i).2 <;> decide] at z
  refine ⟨z,⟨?_,?_⟩,?_,f⟩
  · intro a
    rw [←z]
    exact a 0 (by decide)
  · intro a
    have u : (v i).1.toNat+(v i).2.toNat=0 := by
      cases e : (v i).1 <;> cases d : (v i).2 <;> simp [nor,e,d] at a ⊢
    rw [u] at h
    have z := Balance.alarm (b:=!(v i).1) (c:=!(v i).2) (s:=feed v (i+1)) h
    rw [Nat.mul_zero,Nat.add_zero] at z
    exact z
  rw [y.2.2,z]
  cases (v i).1 <;> cases (v i).2 <;> decide

def signal (x : Row) := ∀j : Nat,j<12 → x (-4355-↑j)=Tile.Mark.symbol.testBit j

theorem output (h : Tile.first (row v w b) t) :
    let z := row v w b
    let a := (v (count w)).1
    let c := (v (count w)).2
    run z (t+3310) (-1556)=a ∧
    run z (t+8700+29*a.toNat) (-3499+29*↑a.toNat)=c ∧
    run z (t+8127) (-3309)=nor a c ∧
    run z (t+10780) (-4355)=nor a c ∧
    (signal (run z (t+10780)) ↔ nor a c=true) ∧
    run z (t+14090) (-5442)=nor a c := by
  obtain ⟨rfl,rfl⟩ := (exactly v w b t).mp h
  obtain ⟨u,y,r,m⟩ := added (reached v w)
  obtain ⟨f,g,c,_⟩ := tested m
  have a := And.intro u (And.intro y (And.intro r (And.intro f (And.intro g c))))
  unfold flag nand both Tile.Mark.present at a
  simp only [Nat.mul_zero,Nat.add_zero,←Ruler.add] at a
  simp only [Ruler.frame] at a
  dsimp only [signal]
  let k := (v (count w)).1.toNat
  rw [show 6+29332*count w+4329=whenZero w+3310 by unfold whenZero;omega,
    show 6+29332*count w+5390+(4329+29*k)=whenZero w+8700+29*k by unfold whenZero;omega,
    show 6+29332*count w+5390+3756=whenZero w+8127 by unfold whenZero;omega,
    show 6+29332*count w+10780+1019=whenZero w+10780 by unfold whenZero;omega,
    show 6+29332*count w+10780+4329=whenZero w+14090 by unfold whenZero;omega] at a
  rw [show (1:Int)-↑(ray w+5890:Nat)+↑(whenZero w+3310:Nat)= -1556 by unfold ray whenZero;omega,
    show (1:Int)-↑(ray w+7333+5890:Nat)+↑(whenZero w+8700+29*k:Nat)= -3499+29*↑k by
      unfold ray whenZero;omega,
    show (1:Int)-↑(ray w+7333+5127:Nat)+↑(whenZero w+8127:Nat)= -3309 by unfold ray whenZero;omega,
    show (-↑(ray w+14666+1492:Nat):Int)+↑(whenZero w+10780:Nat)= -4355 by unfold ray whenZero;omega,
    show (1:Int)-↑(ray w+14666+5890:Nat)+↑(whenZero w+14090:Nat)= -5442 by
      unfold ray whenZero;omega] at a
  simp only [show ∀j : Nat,(-↑(ray w+14666+1492+j:Nat):Int)+↑(whenZero w+10780:Nat)=
    -4355-↑j by intro;unfold ray whenZero;omega] at a
  exact a

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
