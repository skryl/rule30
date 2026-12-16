import Rule30.DrumEastRollLive
import Rule30.DrumPitchCarryCoordinates

/-! Literal read and write coordinates on one ordinary orbit. The
two input values alternate forever on a fixed periodic program. -/
namespace Rule30.DrumEast.Roll
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 40000000
open Fifo (choose wide middle)

open Rotor.Front.Pulse (eventuallyRepeats half_period)
open DrumMirror.Rail (shifted)

def time (j : Nat) := 2730+6864*j
def site (j : Nat) := -1261-3168*(j:Int)
def writeTime (j : Nat) := 7696+6864*j
def writeSite (j : Nat) := -3047-3168*(j:Int)
def front (a b : Bool) : Nat → Bool
  | 0 => a
  | j+1 => front b a j

variable (a b : Bool) (tail : Row)

theorem epoch (j : Nat) :
    Live (frame (base a b tail) (165+528*j)) (front a b j) (front b a j) := by
  induction j with
  | zero => exact live a b tail
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,frame_add]
    exact ih.next

theorem atSame {x : Row} {u v : Nat} {i j : Int} (e : u=v) (s : i=j) :
    run x u i=run x v j := by rw [e,s]

theorem visible (j : Nat) :
    run (row a b tail) (time j) (site j)=front a b j ∧
    run (row a b tail) (writeTime j) (writeSite j)=front a b j := by
  have e := (epoch a b tail j).pin
  have u := (epoch a b tail j).port
  rw [← frame_add,frame] at e u
  rw [row,shifted,shifted]
  refine ⟨Eq.trans ?_ e,Eq.trans ?_ u⟩
  · unfold time site
    exact atSame (by omega) (by omega)
  unfold writeTime writeSite
  exact atSame (by omega) (by omega)

theorem periodic : eventuallyRepeats (row a b tail) := by
  apply half_period (13*693) (13*165) 10032 (-12-19*693) (by decide)
  intro i l
  let k := i+12+19*693
  have neg : k<0 := by unfold k;omega
  have u := (epoch a b tail 1).left k neg
  have v := (epoch a b tail 0).left k neg
  rw [frame] at u v
  rw [Ruler.frame,Ruler.frame,row,shifted,shifted]
  refine Eq.trans ?_ ((u.trans v.symm).trans ?_)
  · unfold k
    exact atSame (by omega) (by omega)
  unfold k
  exact atSame (by omega) (by omega)

theorem memory {x : Row} {u v : Bool} (h : Live x u v) (w : Bool) :
    frame (set x w) 45 11=v ∧ frame (set x w) (528+45) 11=w ∧
      Live (frame (set x w) (528+528)) v w := by
  have a := Live.write h w
  rw [frame_add,frame_add]
  exact ⟨a.pin,a.next.pin,a.next.next⟩

end Rule30.DrumEast.Roll
