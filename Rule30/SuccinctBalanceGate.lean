import Rule30.SuccinctBalanceFields

/-! Single raw cells at the first match. All sixteen binary
truth tables appear together, including the two input projections
and all four nonsymmetric two-input operations with one high or
one low entry. The physical sites do not depend on the operands. -/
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
attribute [local irreducible] Rule30.run
set_option maxHeartbeats 8500000
set_option maxRecDepth 6000

/-- Sites counted westward from the end of the leftmost receiver. -/
def atSite (j d : Nat) : Int := -4355-7714*↑j-↑d

def readable (d : Nat) := d≤524 ∨ 1346≤d ∧ d≤2050

def localBit (a b : Bool) (d : Nat) :=
  let e := 29*(a.toNat+b.toNat)
  if d≤524 then (Pilot.state true).testBit (3+d+e)
  else (pending (!a)).testBit (d-1346+e)

variable {v : Plan} {w : List Bool} {b : Bool} {j m r d : Nat}

theorem outputAt (h : wins (row v w b) j m r) (l : readable d) :
    run (row v w b) r (atSite j d)=
      localBit (v (count w+j)).1 (v (count w+j)).2 d := by
  obtain ⟨rfl,k,rfl⟩ := (race _ _ _ _ _ _).mp h
  have e := surround (live (onset v w) j)
  have l₀ : 1025≤whenZero w := by unfold whenZero;omega
  have u := bound v (count w+j)
  have p : moment v w (whenZero w) j+1019=whenZero w+21618*j+10780+29*m := by
    unfold moment delay
    omega
  rw [←Ruler.add,p] at e
  change _ = if d≤524 then (Pilot.state true).testBit (3+d+delay v (count w+j))
    else (pending (!(v (count w+j)).1)).testBit (d-1346+delay v (count w+j))
  have s : delay v (count w+j)=29*m := by unfold delay;omega
  rw [s]
  unfold readable at l
  split
  · have f := e.1 (3+d+29*m) (by omega)
    rw [←f,West,drop,Three.western,Ruler.frame,triggerRay]
    unfold atSite
    congr 1 <;> omega
  have f := e.2 (d-1346+29*m) (by omega)
  rw [←f,West,drop,Three.western,Ruler.frame,triggerRay]
  unfold atSite
  congr 1 <;> omega

/-- Mask digits from most to least significant correspond to
00, 01, 10 and 11. The function simply labels existing sites. -/
def tap : Nat → Nat
  | 0 => 2
  | 1 => 5
  | 2 => 1424
  | 3 => 1379
  | 4 => 1383
  | 5 => 1376
  | 6 => 14
  | 7 => 3
  | 8 => 0
  | 9 => 10
  | 10 => 1392
  | 11 => 1390
  | 12 => 1382
  | 13 => 1377
  | 14 => 1
  | _ => 7

def gate (i : Nat) (a b : Bool) := i.testBit (3-(2*a.toNat+b.toNat))

theorem table : ∀i : Fin 16,readable (tap i.val) ∧ ∀a b : Bool,
    localBit a b (tap i.val)=gate i.val a b := by
  unfold readable
  decide +kernel

theorem completeAt (h : wins (row v w b) j m r) (i : Fin 16) :
    run (row v w b) r (atSite j (tap i.val))=
      gate i.val (v (count w+j)).1 (v (count w+j)).2 :=
  (outputAt h (table i).1).trans ((table i).2 _ _)

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
