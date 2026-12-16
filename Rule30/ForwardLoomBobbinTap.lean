import Rule30.ForwardLoomBobbinAlarm

/-! Separate single-cell contacts for the head and appending
decision of each source command. The payload follows the decision.
The positions depend on the command number and the wrap alone. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile
open HiddenTile.Holly (Phase Held)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Holly.Home.Nine.Seven (Tap raw sample)
open Ruler (frame)

def readAt (u : Bool) (r : Fin 5) : Tap :=
  (if u then [(0,-63),(3,277),(12,104),(17,318),(21,136)]
    else [(0,303),(3,257),(12,-63),(17,148),(21,-64)])[r.val]!

def strobeAt (u : Bool) (r : Fin 5) : Tap :=
  (if u then [(1,-63),(5,317),(14,9),(19,225),(24,247)]
    else [(1,130),(5,351),(14,-62),(19,214),(24,-64)])[r.val]!

def cells (u : Bool) (r : Fin 5) : List Int :=
  (if u then [[-64,-63,-60,-57,-56],[-64,-62,269,-60,-59],[-63,43,-61,-60,-58],
       [-64,-63,-61,-57,-55],[-64,-62,29,57,-60]]
    else [[387,-63,-60,-57,-56],[-64,-62,179,-60,-59],[-63,-61,-60,-58,-55],
       [-64,-63,-61,-57,-55],[-64,-62,-60,-59,-58]])[r.val]!

def atTime (r : Fin 5) : Nat := [2,8,16,20,28][r.val]!
def writeAt (u : Bool) (r s : Fin 5) : Tap := (atTime r,(cells u r)[s.val]!)
def emitted (u : Bool) (i : Mode) (r : Fin 5) :=
  (heads u i)[r.val]?.getD false
def payload (b : Bool) (r : Fin 5) : Word :=
  if b then [P,Y,X,[false],Z][r.val]! else []
def Bounds (p : Tap) := -64≤p.2 ∧ p.1≤57 ∧ p.2+↑p.1≤399
instance (p : Tap) : Decidable (Bounds p) := by unfold Bounds;infer_instance

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option Elab.async false

theorem timed (u : Bool) (r : Fin 5) :
    (readAt u r).1<(strobeAt u r).1 ∧ (strobeAt u r).1<atTime r ∧
    (∀s : Fin 5,r.val<s.val → atTime r<(readAt u s).1) ∧
    ((cells u r).length=5 ∧ (cells u r).Nodup) := by decide +revert +kernel

theorem bounds (u : Bool) (r : Fin 5) :
    Bounds (readAt u r) ∧ Bounds (strobeAt u r) ∧ ∀s : Fin 5,Bounds (writeAt u r s) :=
  by decide +revert +kernel

theorem inputs (u : Bool) (i : Mode) (r : Fin 5) :
    sample (code i) (readAt u r)=emitted u i r ∧
    sample (code i) (strobeAt u r)=emitted u i r := by
  cases i <;> decide +revert +kernel

theorem outputs (u : Bool) (i : Mode) (r s : Fin 5) :
    sample (code i) (writeAt u r s)=(payload (emitted u i r) r)[s.val]?.getD false := by
  cases i <;> decide +revert +kernel

theorem occupied (i : Mode) : sample (code i) (57,255)=decide (i≠.e) := by
  cases i <;> decide +kernel

variable {x y : Row} {i : Phase}

theorem capture (g : Held x (turn (opcode 5) y) i) (p : Tap) (l : Bounds p) :
    raw x p=sample i p := by
  unfold Bounds at l
  obtain ⟨_,z,h,e⟩ := (flying g).launching.free
  have m := h.raw.after (m:=(1048+p.2-↑p.1).toNat+1) p.1 (by omega)
    (1048+p.2-↑p.1).toNat (by omega)
  have u := Ruler.same e p.1 (p.2-↑p.1) (by unfold rail;omega)
  rw [frame,frame,Int.sub_add_cancel] at u
  rw [show (-1048:Int)+↑p.1+↑(1048+p.2-↑p.1).toNat=p.2 by omega,←u,
    start,Fir.view_run,Fir.view,←run_add] at m
  change sample i p=run (Recurrent.frame x 5) (887+p.1) (-754+p.2) at m
  rw [show (-754:Int)+p.2= -784+p.2+6*↑(5:Nat) by omega,←resumed,
    show 13*5+(887+p.1)=952+p.1 by omega] at m
  exact m.symm

end Rule30.ForwardLoom.Bobbin
