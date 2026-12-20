import Rule30.GridRevisitVisitQuadPulseSpread

/-!
A direct finite supply for the three-operation readback. Its two operands are encoded in 42 cells. One other independent site selects the later marker. The unbounded spare count survives the readback and both possible diagnostic assignments.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Copy
open Field.Machine (Fixed.supply Fixed.start)

def start (u : Nat) := 16+56*(8193+u)
def stock (b c : Bool) := Rec.concat (mount (word b c true false)) 42 Odometer.blank
def load (u : Nat) (h b c : Bool) := Fixed.supply (8193+u) h (stock b c)
def spare (u : Nat) := 24577+3*u

theorem loaded (u : Nat) (h b c : Bool) :
    Installed (load u h b c) (start u) (spare u) h b c true false := by
  obtain ⟨a,t⟩ := Fixed.start (8193+u) h (stock b c)
  unfold load start
  rw [show 3*(8193+u)=2+spare u by unfold spare;omega] at a
  refine ⟨a,?_⟩
  intro j l
  rw [t,stock,Rec.concat,if_pos l]

theorem finite (u : Nat) (h b c : Bool) (r : Nat) :
    load u h b c (start u+42+r)=false := by
  rw [Nat.add_assoc]
  change drop (Fixed.supply _ _ (stock b c)) (16+56*(8193+u)) (42+r)=_
  rw [(Fixed.start _ _ _).2,stock,Rec.concat,if_neg (by omega)]
  rfl

theorem replay (u : Nat) (h b c : Bool) :
    let x := load u h b c
    let n := start u
    steps x 54 (n+39)=answer b c ∧
    steps x 196616 (n+39)=answer b c ∧
    steps x 294920 (n+40)=answer b c ∧
    steps x 294920 (n+41)=(b && !c) ∧
    Running (steps x 294912) n (3*(u+1)) h ∧
    ∀z, Flow (set x n 54 39 z) n (spare u) 54 h b c z := by
  have a := loaded u h b c
  have w : 24576≤spare u := by unfold spare;omega
  have g := result a w
  have v := natural a w
  have r := g.2.2.2.2
  rw [show 2+(spare u-24576)=3*(u+1) by unfold spare;omega] at r
  exact ⟨g.1,g.2.1,v.1,v.2,r,assigned a (by unfold start;omega) w⟩

end Quad.Pulse.Copy

end Rule30.Grid.Revisit.Visit
