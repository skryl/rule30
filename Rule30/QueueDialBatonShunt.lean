import Rule30.QueueDialBatonEdit
import Rule30.PentaDrumLine

/-! The word 152 on 23 cells moves the receiver register four additional sites west. Two ordinary turns finish the 39-tick block. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}
open Routing Routing.Op
open Control hiding Word

def shunt : Op := ⟨13,23,152,12⟩
def spin := Dense.cmd 140453
def outputPhase (s : Digit) : Digit := if s.val<2 then 3 else 2

theorem shiftSafe : shunt.Safe := by constructor <;> decide +kernel
theorem spinSafe : spin.Safe := Dense.shielded (by decide +kernel)

theorem shifted (h : Held x (shunt.load y) s) :
    Held (shunt.turn x) y (outputPhase s) := by
  obtain ⟨p,l⟩ := readied shiftSafe h.base
  refine ⟨l,Op.act shiftSafe p h.data ?_⟩
  exact (by decide +kernel : ∀i:Digit,∀k:Fin 8,shunt.gate 8 (Five.packet i)
    (Five.packet (outputPhase i)) k.val=true) s

set_option maxHeartbeats 1000000 in
private theorem spins : ∀i:Digit,∀k:Fin 128,spin.gate 8 (Five.packet i)
    (Five.packet (i+1)) k.val=true := by decide +kernel

theorem rotated (h : Held x (spin.load y) s) : Held (spin.turn x) y (s+1) := by
  obtain ⟨p,l⟩ := readied spinSafe h.base
  exact ⟨l,Op.act spinSafe p h.data (spins s)⟩

def west4 (x : Row) : Row := fun i => x (i-4)
def boost (y : Row) := shunt.load (spin.load (spin.load y))

theorem drift (x : Row) :
    spin.turn (spin.turn (shunt.turn x))=west4 (stepBy x 1) := by
  funext i
  change run (fun j => run (fun k => run x 13 (k+13-23)) 13 (j+13-19))
    13 (i+13-19)=run x 39 (i-4-18)
  simp only [show ∀a:Int,a+13-23=a-10 by intro;omega,show ∀a:Int,a+13-19=a-6 by intro;omega]
  rw [Recurrent.translate,←run_add,Recurrent.translate,←run_add,
    show i-6-6-10=i-4-18 by omega]

theorem pushed (h : Held x (boost y) s) :
    Held (west4 (stepBy x 1)) y (outputPhase s+1+1) := by
  rw [←drift]
  exact rotated (rotated (shifted h))

def train : Word := [true,true,true,true,true]
def entrance := boost (Five.load train profile)
def carry (s : Digit) := Five.eval train (outputPhase s+1+1)

theorem commute (x : Row) (t : Nat) :
    stepBy (west4 x) t=west4 (stepBy x t) := by
  funext i
  unfold stepBy west4 Recurrent.frame
  rw [Recurrent.translate]
  congr 1;omega

theorem receivedAt (h : Held x entrance s) :
    Ready (west4 (stepBy x 6)) (carry s) := by
  have f : Live (west4 (stepBy x 1)) train profile (outputPhase s+1+1) := pushed h
  have g : Ready (stepBy (west4 (stepBy x 1)) 5) (carry s) := f.finish
  rw [commute,←Print.split] at g
  exact g

end Rule30.Penta.Dial.Baton
