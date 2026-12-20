import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoKeep

/-!
Repeated nondestructive gates, even after an arbitrary number of ordinary decrement stages. All cuts belong to the same row. Choosing another cut is a statement about timing, not a physical instruction selector.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Keep
open Three (western)
open Ruler (frame)

variable {x : Row} {w i j h : Nat}

theorem next (a : Echo.At x w i) : Echo.At (frame x 408) (w+632) i := by
  obtain ⟨_,p,r⟩ := read a.space a.stored (a.tape.trans loaded)
  exact ⟨by omega,p,r⟩

theorem retain (a : Echo.At x w i) (k : Nat) :
    Echo.At (frame x (408*k)) (w+632*k) i := by
  induction k with
  | zero => rw [Ruler.origin];exact a
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Ruler.add,←Nat.add_assoc]
    exact next ih

theorem replay (l : j≤2*h) (k : Nat) :
    Echo.At (frame (input h) (date j+408*k)) (cut (j+k)) (2*h-j) := by
  rw [Ruler.add,show cut (j+k)=cut j+632*k by unfold cut;omega]
  exact retain (orbit l) k

theorem gate (l : j≤2*h) (k : Nat) :
    Rule30.run (input h) (reportTime j+408*k) (site j-224*↑k)=decide (j<2*h) := by
  have a := replay l k
  have g := (read a.space a.stored (a.tape.trans loaded)).1
  rw [←Ruler.add,show date j+408*k+220=reportTime j+408*k by unfold reportTime;omega,Ruler.frame,
    show (2-↑(cut (j+k)+278:Nat)+↑(reportTime j+408*k):Int)=site j-224*↑k by
      unfold site reportTime cut date;omega,
    show decide (0<2*h-j)=decide (j<2*h) by simp;omega] at g
  exact g

theorem always (h k : Nat) :
    Rule30.run (input h) (220+408*k) (-92-224*↑k)=decide (0<h) := by
  have g := gate (j:=0) (h:=h) (by omega) k
  rw [show decide (0<2*h)=decide (0<h) by simp] at g
  exact g

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Keep

end Rule30.Grid.Revisit.Visit
