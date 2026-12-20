import Rule30.GridRevisitVisitThreeSignal

/-!
The twenty launcher cells and five register cells alone force the five-tick increment. The exterior can be entirely arbitrary. Replacing the three register cells does not alter the launcher.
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

namespace Three
open Ruler (frame)

variable {x y : Row} {k : Nat}

theorem sameField (h : Shows x k) (d : Shows y k) (z : Int)
    (l : -37≤z) (u : z≤ -33) : x z=y z := by
  obtain ⟨f,g,p,q,r⟩ := h
  obtain ⟨a,b,c,d,e⟩ := d
  rcases (by omega : z= -33 ∨ z= -34 ∨ z= -35 ∨ z= -36 ∨ z= -37) with
    rfl|rfl|rfl|rfl|rfl
  · exact f.trans a.symm
  · exact g.trans b.symm
  · exact p.trans c.symm
  · exact q.trans d.symm
  exact r.trans e.symm

theorem sameMark (h : fires x) (d : fires y) (z : Int)
    (l : -32≤z) (u : z≤ -13) : x z=y z := by
  let r := (-13-z).toNat
  have g : r<20 := by unfold r;omega
  rw [show z= -(↑(13+r:Nat):Int) by unfold r;omega]
  exact (h r g).trans (d r g).symm

theorem increment (p : fires x) (h : Shows x k) :
    Shows (frame x 5) (k+1) := by
  have e (z : Int) (l : -37≤z) (u : z≤ -33) :
      frame x 5 z=frame (deck k) 5 z := by
    apply light_cone
    intro i a b
    by_cases f : i≤ -33
    · exact sameField h (loaded k).showing i (by omega) f
    exact sameMark p (loaded k).fires i (by omega) (by omega)
  unfold Shows
  rw [e (-33) (by decide) (by decide),e (-34) (by decide) (by decide),
    e (-35) (by decide) (by decide),e (-36) (by decide) (by decide),
    e (-37) (by decide) (by decide)]
  exact (loaded k).done.showing

theorem set (p : fires x) (h : Shows x k) (v : Nat) :
    fires (write x v) ∧ Shows (write x v) v ∧ Shows (frame (write x v) 5) (v+1) := by
  have f : fires (write x v) := by
    intro r l
    change write x v _=_
    rw [elsewhere _ _ _ (by unfold slot;omega)]
    exact p _ l
  have g : Shows (write x v) v := by
    obtain ⟨_,a,_,b,_⟩ := h
    exact ⟨rfl,a,rfl,b,rfl⟩
  exact ⟨f,g,increment f g⟩

end Three

end Rule30.Grid.Revisit.Visit
