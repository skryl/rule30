import Rule30.GridRevisitVisitQuadPulseBeatRoom

/-!
An indefinite guarantee for the high-bit write. The editable three-bit counter and the older unbounded counter advance together. Subsequent edits are possible at every visit, and the ordinary continuation from each such state has all the asserted later counts.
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

namespace Quad.Pulse.Beat.Toggle.Triad
open Ruler (frame)
open Three (East)

def Joint (x : Row) (j v : Nat) :=
  Ready x v ∧ Grows (frame x 65) (j+1) ∧ 0<j

variable {x : Row} {j v k : Nat}

theorem start (j : Nat) (l : 0<j) :
    Joint (frame (runFrom false) (96*j+31)) j j := by
  refine ⟨visit _,?_,l⟩
  rw [←Ruler.add,show 96*j+31+65=96*(j+1) by omega]
  simpa only [Nat.zero_add] using primary.after (j+1)

theorem Joint.set (q : Joint x j v) (p : v%2=k%2) : Joint (assignHigh x k) j k := by
  have a := q.1.replace p
  have e : Patch x (assignHigh x k) 38 := by
    intro i l
    exact cell x k i (by omega) (by omega)
  have f : East (frame (assignHigh x k) 65) 4 := by
    intro z l
    rw [a.1.stays _ _ l];rfl
  exact ⟨a,Patch.keep q.2.1 e f (by unfold room;have := q.2.2;omega),q.2.2⟩

theorem Joint.after (q : Joint x j v) (d : Nat) :
    Joint (frame x (96*d)) (j+d) (v+d) := by
  refine ⟨q.1.after d,?_,Nat.lt_of_lt_of_le q.2.2 (by omega)⟩
  rw [←Ruler.add,Nat.add_comm (96*d),Ruler.add,show j+d+1=j+1+d by omega]
  exact q.2.1.after d

theorem Joint.shows (q : Joint x j v) :
    Displays x v ∧ Status (frame x 65) (j+1) false := ⟨q.1.showing,q.2.1.status⟩

theorem forever (j k : Nat) (p : 0<j) (l : j%2=k%2) (d : Nat) :
    let x := frame (runFrom false) (96*j+31)
    let y := assignHigh x k
    Displays (frame y (96*d)) (k+d) ∧
    Status (frame y (96*d+65)) (j+d+1) false ∧
    frame y (96*d+65+8) (2-↑(port (j+d+1)))=true := by
  have f := (((start j p).set l).after d).shows
  rw [←Ruler.add] at f
  exact ⟨f.1,f.2,by rw [Ruler.add];exact f.2.raw (by omega)⟩

end Quad.Pulse.Beat.Toggle.Triad

end Rule30.Grid.Revisit.Visit
