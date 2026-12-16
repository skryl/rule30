import Rule30.DrumEastLampLive
import Rule30.DrumEastRoll

/-! Literal read and write coordinates on one ordinary orbit. The
two input values alternate forever on a fixed periodic program. -/
namespace Rule30.DrumEast.Lamp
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

open Roll (front atSame)
open Recurrent (translate)

def block (j : Nat) := 90+220*j
def time (j : Nat) := 3510+8580*j
def site (j : Nat) := -1621-3960*(j:Int)
def lightTime (j : Nat) := 3596+8580*j
def lightSite (j : Nat) := -1657-3960*(j:Int)
def writeTime (j : Nat) := 10452+8580*j
def writeSite (j : Nat) := -4319-3960*(j:Int)
def epoch (x : Row) (j : Nat) := frame x (225+660*j)

variable (a b : Bool) (tail : Row)

theorem active (j : Nat) :
    Live (epoch (base a b tail) j) (front a b j) (front b a j) := by
  unfold epoch
  induction j with
  | zero => exact live a b tail
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,frame_add]
    exact ih.advance

theorem alignment (j : Nat) (i : Int) :
    run (frame (epoch (base a b tail) j) 51) 8 i=
    run (row a b tail) (lightTime j) (i-(1668+3960*(j:Int))) := by
  rw [epoch,← frame_add]
  unfold frame
  rw [translate,← run_add,row,shifted]
  unfold lightTime
  exact atSame (by omega) (by omega)

theorem visible (j : Nat) :
    run (row a b tail) (time j) (site j)=front a b j ∧
    run (row a b tail) (lightTime j) (lightSite j)=front a b j ∧
    run (row a b tail) (writeTime j) (writeSite j)=front a b j := by
  have e := (active a b tail j).pin
  have v := (active a b tail j).emit
  have u := (active a b tail j).port false
  rw [alignment,show 11-(1668+3960*(j:Int))=lightSite j by unfold lightSite;omega] at v
  rw [physical,Bool.xor_false] at u
  rw [epoch,← frame_add,frame] at e u
  refine ⟨?_,v,?_⟩
  · rw [row,shifted]
    refine Eq.trans ?_ e
    unfold time site
    exact atSame (by omega) (by omega)
  rw [row,shifted]
  refine Eq.trans ?_ u
  unfold writeTime writeSite
  exact atSame (by omega) (by omega)

theorem pitch (j : Nat) :
    Penta.Tern.pin (row a b tail) (block j)=front a b j ∧
    Penta.Tern.lamp (row a b tail) (block j+2)=front a b j ∧
    Penta.Tern.holds (row a b tail) (block j) (Penta.Tern.phase true) := by
  have e := visible a b tail j
  refine ⟨?_,?_,?_⟩
  · rw [Penta.Tern.pin,Penta.Tern.frame]
    refine Eq.trans ?_ e.1
    unfold block time site
    exact atSame (by omega) (by omega)
  · rw [Penta.Tern.lamp]
    refine Eq.trans ?_ e.2.1
    unfold block lightTime lightSite
    exact atSame (by omega) (by omega)
  have u := (active a b tail j).first
  rw [epoch,← frame_add] at u
  have g (v : Bool) : 975945+2048*v.toNat=DrumPitch.Carry.feed true v := by cases v <;> rfl
  rw [g] at u
  rw [DrumPitch.Carry.display]
  have d : DrumPitch.Carry.stage (row a b tail) (block j)=frame (base a b tail) (225+660*j+45) := by
    funext i
    rw [DrumPitch.Carry.stage,row,shifted,frame]
    unfold block
    exact atSame (by omega) (by omega)
  rw [d]
  exact DrumPitch.Carry.phaseIn (b:=front a b j) u

theorem periodic : eventuallyRepeats (row a b tail) := by
  apply half_period (13*885) (13*225) 12540 (-12-19*885) (by decide)
  intro i l
  let k := i+12+19*885
  have neg : k<0 := by unfold k;omega
  have u := (active a b tail 1).left k neg
  have v := (active a b tail 0).left k neg
  rw [epoch,frame] at u v
  rw [Ruler.frame,Ruler.frame,row,shifted,shifted]
  refine Eq.trans ?_ ((u.trans v.symm).trans ?_)
  · unfold k
    exact atSame (by omega) (by omega)
  unfold k
  exact atSame (by omega) (by omega)

end Rule30.DrumEast.Lamp

