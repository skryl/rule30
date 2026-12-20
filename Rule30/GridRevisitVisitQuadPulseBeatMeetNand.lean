import Rule30.GridRevisitVisitQuadPulseBeatMeetResult
import Rule30.BobbinLogicTailBoundaryPulseFeed

/-!
The threshold gate launches any prescribed number of consecutive NAND instructions on the same periodic-exterior row. At each step the current result is a literal cell. Changing the single generated gate site changes the stream's first operand.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (western)
open Field.Pair.BoundaryPulse (Nand.Stream.state)

def budget (d : Nat) := 61+1599*d
def init (h j k : Nat) (b : Bool) (d : Nat) (f : Nat → Bool) :=
  input h j k b (budget d) (Field.Pair.BoundaryPulse.Meet.stock f)
def probe (x : Row) (w u : Nat) :=
  western (frame x (42+1063*u)) (w+60+1599*u)

variable {x : Row} {w h j k d u : Nat} {z : Bool} {f : Nat → Bool}

theorem stream (a : Carries x w z (budget d) (Field.Pair.BoundaryPulse.Meet.stock f))
    (e : 2≤w) (l : u≤d) : probe x w u=Field.Pair.BoundaryPulse.Nand.Stream.state f z u := by
  let n := 100+2126*u
  have v := view x n
  have len : (Field.register z).length≤12 := by cases z <;> decide
  have m := (v.history e (u:=Field.register z) (by unfold n;omega)).mpr a.1
  have t := Field.Pair.BoundaryPulse.Meet.registerPrefix f u (by omega) ⟨m⟩
    (by rw [v.tail (by omega)];exact fun i p => a.2 i (by unfold budget;omega))
  rw [show n+w+60+1599*u=n+(w+60+1599*u) by omega] at t
  change drop (western (frame x (42+1063*u))) (w+60+1599*u) 0=_
  rw [←(v.advance (42+1063*u)).tail (by unfold n;omega)]
  exact t

theorem instructions (l : k≤h) (p : 223+budget d≤room j) (b : Bool) (f : Nat → Bool) :
    let x := init h j k b d f
    let w := width h
    (∀r,Active (frame x (96*r)) (w+port (j+r)) (j+r) false) ∧
    western (frame x (96*k+40)) (w+30)=(decide (k<h) && b) ∧
    (∀u≤d,western (frame x (96*k+182+1063*u)) (w+283+1599*u)=
      Field.Pair.BoundaryPulse.Nand.Stream.state f (!(decide (k<h) && b)) u) ∧
    ∀z,∀u≤d,western (frame (force (frame x (96*k+40)) (w+30) z)
      (142+1063*u)) (w+283+1599*u)=Field.Pair.BoundaryPulse.Nand.Stream.state f (!z) u := by
  obtain ⟨a,g,c,v⟩ := launchNand l p b (Field.Pair.BoundaryPulse.Meet.stock f)
  refine ⟨a,g,?_,?_⟩
  · intro u q
    rw [show 96*k+182+1063*u=96*k+140+(42+1063*u) by omega,Ruler.add]
    exact stream c (by omega) q
  intro z u q
  rw [show 142+1063*u=100+(42+1063*u) by omega,Ruler.add _ 100]
  exact stream (v z) (by omega) q

end Quad.Pulse.Beat.Toggle.Meet.Lane

end Rule30.Grid.Revisit.Visit
