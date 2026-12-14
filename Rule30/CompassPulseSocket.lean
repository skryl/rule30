import Rule30.CompassPulseWord

/-!
The pair of equal zero flags is a physical gate input. Its value
selects the parity write one or two ticks later. A second raw cell
executes the corresponding carry at tick two.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse
open Ruler (frame origin)

structure Socket (x : Row) (r w : Int) (z p c : Bool) : Prop where
  span : w=r+2 ∨ w=r+3
  flag : x w=z
  twin : x (w+1)=z
  dark : ∀ j, r<j → j<w → x j=false
  old : x r=p
  carry : x (r-1)=c

def flight (r w : Int) := (w-r-1).toNat
def pair (p c : Bool) := (!p).toNat + 2*c.toNat

namespace Socket
variable {x : Row} {r w : Int} {z p c : Bool}

theorem writes (h : Socket x r w z p c) :
    frame x (flight r w) r=(p ^^ z) ∧
    frame x 2 (r-1)=(c ^^ (z && !p)) := by
  have l (j : Int) : frame x 1 j=(x j ^^ (x (j+1) || x (j+2))) := by
    rw [update,origin]
  rw [show (2:Nat)=1+1 by decide,update x 1 (r-1),Int.sub_add_cancel,
    show r-1+2=r+1 by omega,l,l,l,Int.sub_add_cancel,show r-1+2=r+1 by omega,
    show r+1+1=r+2 by omega,show r+1+2=r+3 by omega,
    h.carry,h.old,h.dark (r+1) (by omega) (by have := h.span;omega)]
  rcases h.span with f|f
  · subst w
    have g : flight r (r+2)=1 := by unfold flight;omega
    rw [g,l,h.old,h.dark (r+1) (by omega) (by omega),h.flag,show r+3=r+2+1 by omega,h.twin]
    cases p <;> cases z <;> cases c <;> exact ⟨rfl,rfl⟩
  subst w
  have g : flight r (r+3)=1+1 := by unfold flight;omega
  rw [g,update,l,l,l,show r+1+1=r+2 by omega,show r+1+2=r+3 by omega,
    show r+2+1=r+3 by omega,show r+2+2=r+3+1 by omega,h.flag,h.twin,h.old,
    h.dark (r+1) (by omega) (by omega),h.dark (r+2) (by omega) (by omega)]
  cases p <;> cases z <;> cases c <;> exact ⟨rfl,rfl⟩

/-- The low bit has active-low polarity. At separation two, the
outputs occupy consecutive ticks. No calibration of the carry
as an address of a larger register is assumed. -/
theorem arithmetic (h : Socket x r w z p c) :
    pair (frame x (flight r w) r) (frame x 2 (r-1))=(pair p c+z.toNat)%4 := by
  rw [h.writes.1,h.writes.2]
  cases p <;> cases c <;> cases z <;> rfl

/-- A diagnostic replacement of only the two pulse cells. -/
def replace (x : Row) (w : Int) (b : Bool) : Row := fun j =>
  if j=w ∨ j=w+1 then b else x j

theorem changed (h : Socket x r w z p c) (b : Bool) :
    Socket (replace x w b) r w b p c := by
  have span := h.span
  refine ⟨span,by simp [replace],by simp [replace],?_,?_,?_⟩
  · intro j a d
    rw [replace,if_neg (by omega),h.dark _ a d]
  · rw [replace,if_neg (by omega),h.old]
  rw [replace,if_neg (by omega),h.carry]

theorem dependency (h : Socket x r w z p c) :
    frame (replace x w (!z)) (flight r w) r=(!frame x (flight r w) r) := by
  rw [(h.changed (!z)).writes.1,h.writes.1]
  cases p <;> cases z <;> rfl

end Socket
end Rule30.Rotor.Front.Pair.Compass.Pulse
