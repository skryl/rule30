import Rule30.CompassBellApertureSevenSoundDark
import Rule30.CompassBellApertureSevenSoundLight

/-! One preparation and a single unconstrained signal. Both outcomes
are independent of every cell strictly east of the signal. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Shell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)
open Packet (Has)

def plate : Nat := 0x6663bc
def Prepared (x : Row) (b : Int) := Lower x b 6 ∧ Has x (b+1) 32 plate
def Input (x : Row) (b : Int) (a : Bool) := Prepared x b ∧ x (b+33)=a

variable {x : Row} {b : Int} {a : Bool}

private theorem literal (x : Row) (i : Int) : Has x i 1 (x i).toNat := by
  intro j l
  rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x i <;> decide

private theorem word (h : Input x b a) :
    Has x (b+1) 33 (Plan.Packed.join 1 32 plate a.toNat) := by
  have g := h.1.2.append (literal x _)
  rwa [show b+1+↑(32:Nat)=b+33 by omega,h.2] at g

theorem off (h : Input x b false) : Canal.Off x b := caseA h.1.1 (word h)

theorem on (h : Input x b true) :
    Canal.trace x b 6 57 ∧ Canal.Pulse (run x 57) b := by
  have g := (word h).append (literal x _)
  cases u : x (b+1+↑(33:Nat)) <;> rw [u] at g
  · exact caseB h.1.1 g
  exact caseC h.1.1 g

theorem reaches (h : Input x b true) (j : Nat) :
    Canal.First x (b-41*↑j) (57+129*j) ∧ Canal.Pulse (run x (57+129*j)) (b-41*↑j) :=
  Canal.deliver (on h).1 (on h).2 j

theorem same {y : Row} (h : Prepared x b) (u : ∀i<b+33,y i=x i) :
    Input y b (y (b+33)) := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro i
    rw [u _ (by omega),h.1]
  intro i l
  rw [u _ (by omega),h.2 i l]

theorem change (h : Prepared x b) (v : Bool) : Input (trial x (b+33) v) b v := by
  have g := same (y:=trial x (b+33) v) h (by intro i l;rw [trial,if_neg (by omega)])
  exact ⟨g.1,by simp [trial]⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Shell
