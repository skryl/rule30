import Rule30.SuccinctBalancePatch

/-! Add an independently supplied two-bit quantity to the sum of the
two selected entries modulo four. Taking the extra quantity to be
zero or one gives the ordinary full adder on three bits. The proof
uses the data-dependent timing of the original charge release inside
the plate. The output cells and read date are independent of all
three operands. -/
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
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
namespace Pins
set_option maxHeartbeats 12500000
set_option maxRecDepth 8000
attribute [local irreducible] Rule30.run

def cue (k : Nat) := (Rearm.carrier 0 (29*k) ++ Rim.stage 2).take 38

variable {x : Row} {n k d : Nat}

theorem trace (a : input x n k) : Shows x n (cue k) := by
  intro i l
  unfold cue at l ⊢
  rw [List.getElem_take]
  rw [List.length_take,List.length_append,show (Rim.stage 2).length=56 by decide,
    show (Rearm.carrier 0 (29*k)).length=29*k by simp [Rearm.carrier]] at l
  by_cases f : i<29*k
  · rw [List.getElem_append_left (by simp [Rearm.carrier];omega)]
    simp only [Rearm.carrier,List.getElem_map,List.getElem_range]
    exact a.1.prior i f
  rw [List.getElem_append_right (by simp [Rearm.carrier];omega)]
  simp only [Rearm.carrier,List.length_map,List.length_range]
  have g := a.2 (i-29*k) (by rw [show (Rim.stage 2).length=56 by decide];omega)
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,show 29*k+(i-29*k)=i by omega] at g
  exact g

def value (z : Nat) := (z.testBit 6).toNat+2*(z.testBit 7).toNat

theorem check : ∀k : Fin 3,∀d : Fin 4,
    value (Rings.advance (cue k.val) (patch d.val))=(k.val+1+d.val)%4 := by
  decide +kernel

def read (x : Row) (o : Int) := (x o).toNat+2*(x (o-1)).toNat

theorem compute (a : input x n k) (h : Strip x n 8 (patch d)) (p : k<3) (q : d<4) :
    read (frame x 38) (-↑(n+6:Nat))=(k+1+d)%4 := by
  have v := h.apply (trace a)
  rw [show (cue k).length=38 by
    rw [cue,List.length_take,List.length_append,show (Rim.stage 2).length=56 by decide];omega] at v
  have a₀ : frame x 38 (-↑(n+6:Nat))=(Rings.advance (cue k) (patch d)).testBit 6 :=
    v 6 (by decide)
  have a₁ : frame x 38 (-↑(n+7:Nat))=(Rings.advance (cue k) (patch d)).testBit 7 :=
    v 7 (by decide)
  rw [read,show (-↑(n+6:Nat):Int)-1= -↑(n+7:Nat) by omega,a₀,a₁]
  exact check ⟨k,p⟩ ⟨d,q⟩

theorem physical (v : Plan) (w : List Bool) (j : Nat) (e : d<4) :
    let a := v (count w+j)
    read (run (board v w j d) (11800+29332*count w+21618*j)) (-4304-7714*↑j)=
      (a.1.toNat+a.2.toNat+1+d)%4 := by
  have g := prepared v w j e
  have h := compute g.1 g.2 (by
    cases (v (count w+j)).1 <;> cases (v (count w+j)).2 <;> decide) e
  rw [←Ruler.add,show visit w j+38=11800+29332*count w+21618*j by unfold visit;omega,
    read,Ruler.frame,Ruler.frame,
    show (-↑(location w j+6:Nat):Int)+↑(11800+29332*count w+21618*j:Nat)=
       -4304-7714*↑j by unfold location;omega,
    show (-↑(location w j+6:Nat):Int)-1+↑(11800+29332*count w+21618*j:Nat)=
       -4304-7714*↑j-1 by unfold location;omega] at h
  exact h

def carryIn (c : Bool) := if c then 0 else 3

theorem full (v : Plan) (w : List Bool) (j : Nat) (c : Bool) :
    let a := v (count w+j)
    read (run (board v w j (carryIn c)) (11800+29332*count w+21618*j)) (-4304-7714*↑j)=
      a.1.toNat+a.2.toNat+c.toNat := by
  have h := physical v w j (d:=carryIn c) (by cases c <;> decide)
  dsimp only at h ⊢
  rw [h]
  cases (v (count w+j)).1 <;> cases (v (count w+j)).2 <;> cases c <;> decide

end Pins
end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
