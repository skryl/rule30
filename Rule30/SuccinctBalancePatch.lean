import Rule30.SuccinctBalancePins

/-! At the common visit the two prepared sites are the low two
digits of a free operand, with a modular offset. Their eastern
neighbors still deliver the active trace determined by the tables. -/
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
set_option maxHeartbeats 8000000
attribute [local irreducible] Rule30.run

def input (x : Row) (n k : Nat) :=
  Arrival x n 0 (29*k) ∧ Shows (frame x (29*k)) n (Rim.stage 2)

variable {x y : Row} {v : Plan} {w : List Bool} {t n k j d : Nat}

theorem entry (v : Plan) (w : List Bool) (j : Nat) :
    let x := frame (row v w true) (visit w j)
    let a := v (count w+j)
    input x (location w j) (a.1.toNat+a.2.toNat) ∧
      Strip x (location w j) 645 (Pilot.plate true) := by
  have h := (added (active (onset v w) j)).2.2.2
  let i := count w+j
  let z := Feedback.load (direct (!(v i).1) true) (Feedback.close (fourth v i))
  obtain ⟨a,b⟩ := boosted (s:=Pilot.load true z) h
  rw [Ruler.add] at b
  have r := And.intro (And.intro a.live b) (Pilot.loaded (b:=true) a.west)
  rw [←Ruler.add,←Ruler.add,
    show whenZero w-1019+21618*j+(10780+976)=visit w j by unfold whenZero visit;omega,
    show whenZero w-1023+29332*j+14666+1430=location w j by
      unfold whenZero location;omega] at r
  exact r

theorem sequence (g : input (frame x t) n k) (d : Nat) :
    input (frame (print x n t d) t) n k := by
  have h := Ruler.same (east x n t d) t
  have u := Meter.same g.1 (fun i e => h i (by omega))
  refine ⟨u,?_⟩
  intro j e
  rw [←g.2 j e,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
    ←Ruler.add,←Ruler.add,←Ruler.add,←Ruler.add,
    Ruler.same (east x n t d) _ _ (by omega),Ruler.same (east x n t d) _ _ (by omega)]

theorem low (d : Nat) (i : Nat) (l : i<6) :
    (Pilot.plate true).testBit i=(patch d).testBit i := by
  rw [patch,Nat.testBit_xor,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬6≤i),
    Bool.false_and,Bool.xor_false]

theorem together (a : Strip (frame x t) n 645 (Pilot.plate true))
    (b : Strip (frame (print x n t d) t) (n+6) 2 (pair d (offset t t))) :
    Strip (frame (print x n t d) t) n 8 (patch d) := by
  rw [show offset t t=0 by unfold offset;omega] at b
  intro i l
  change frame (print x n t d) t (-↑(n+i:Nat))=_
  by_cases e : i<6
  · rw [Ruler.same (east x n t d) _ _ (by omega)]
    exact (a i (by omega)).trans (low d i e)
  have f : frame (print x n t d) t (-↑(n+6+(i-6):Nat))=(pair d 0).testBit (i-6) :=
    b _ (by omega)
  change frame (print x n t d) t _=((patch d >>> 6)%2^2).testBit (i-6) at f
  rw [show n+6+(i-6)=n+i by omega,Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : i-6<2),Bool.true_and,Nat.testBit_shiftRight,
    show 6+(i-6)=i by omega] at f
  exact f

def board (v : Plan) (w : List Bool) (j d : Nat) :=
  print (row v w true) (location w j) (visit w j) d

theorem prepared (v : Plan) (w : List Bool) (j : Nat) (e : d<4) :
    let x := frame (board v w j d) (visit w j)
    let a := v (count w+j)
    input x (location w j) (a.1.toNat+a.2.toNat) ∧ Strip x (location w j) 8 (patch d) := by
  have a := entry v w j
  refine ⟨sequence a.1 d,together a.2 ?_⟩
  apply aligned (priorPlate v w j) (by unfold location;omega) a.2 _ e (Nat.le_refl _)
  exact idlePeriod (by decide) (off v w) (by
    rw [boundary]
    exact ((safe v 0 0).pre (p:=23) (k:=6) (by decide)).fixed)

end Pins
end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
