import Rule30.GridRevisitVisitQuadPulseBeatMeetMarker

/-!
A moving-coordinate view of any ordinary Rule 30 row. Enlarging the eastern margin as a function of the requested time transports finite tape theorems exactly, including single-site edits, with no hypotheses on the input exteriors.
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
open Three (western)
open Ruler (frame)

def crop (x : Row) (n : Nat) : Tape := fun i => x (↑n-↑i)
def View (v : Tape) (x : Row) (n m : Nat) :=
  ∀i : Nat,m≤i → v i=x (↑n-↑i)

variable {v : Tape} {x : Row} {n m w t : Nat} {u : Trace}

theorem view (x : Row) (n : Nat) : View (crop x n) x n 0 := fun _ _ => rfl

theorem View.advance (h : View v x n m) (t : Nat) :
    View (steps v t) (frame x t) n (m+2*t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    intro i l
    obtain ⟨i,g⟩ := Nat.exists_eq_add_of_le (by omega : 2≤i)
    rw [Nat.add_comm 2 i] at g
    subst g
    rw [steps,push,Three.drift,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show (↑n-↑(i+2:Nat)+1:Int)= ↑n-↑(i+1:Nat) by omega,
      show (↑n-↑(i+2:Nat)+2:Int)= ↑n-↑i by omega]

theorem View.edit (h : View v x n m) (w : Nat) (z : Bool) :
    View (RingScan.replace v (n+w) z) (force x w z) n m := by
  intro i l
  simp only [RingScan.replace,force,h i l,show ((↑n-↑i:Int)= -↑w)=(i=n+w) by apply propext;omega]

theorem View.tail (h : View v x n m) (d : m≤n+w) :
    drop v (n+w)=drop (western x) w := by
  funext i
  rw [drop,drop,western,h _ (by omega),show (↑n-↑(n+w+i:Nat):Int)= -↑(w+i:Nat) by omega]

theorem View.trit (h : View v x n m) (e : 2≤w) (d : m+2*t≤n) :
    state (push (steps v t)) (n+w)=Toggle.trit x w t := by
  obtain ⟨w,l⟩ := Nat.exists_eq_add_of_le e
  rw [Nat.add_comm 2 w] at l
  subst l
  rw [←Nat.add_assoc,Growth.decode,Toggle.trit,h.advance _ _ (by omega),h.advance _ _ (by omega),
    show (↑n-↑(n+w:Nat):Int)= 2-↑(w+2:Nat) by omega,
    show (↑n-↑(n+w+1:Nat):Int)= 1-↑(w+2:Nat) by omega]

theorem View.history (h : View v x n m) (e : 2≤w) (l : m+2*u.length≤n) :
    Future v (n+w) u ↔ Shows x w u := by
  constructor
  · intro f t d
    rw [←h.trit e (by omega)]
    exact sample f d
  intro f
  apply gathered
  intro t d
  rw [h.trit e (by omega)]
  exact f t d

end Quad.Pulse.Beat.Toggle.Meet.Lane

end Rule30.Grid.Revisit.Visit
