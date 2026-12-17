import Rule30.BobbinCrossingTemplate

/-! Every preparation uses the same western pad and a common delay chosen before the input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Crossing
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Pin (rate top pattern header input live elapsed time returnDate)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {w : Word} {a b : Bool} {i j k m n p r s t : Nat}

def laps (n : Nat) := 2544+n
def opening (n : Nat) := 131174+8192*laps n
def due (n : Nat) := opening n+154
def base (n : Nat) := pin+↑(due n)
def floor (n : Nat) := base n-369-41*↑(due n)

def pad := Copper.stitch (pattern pin (bits true true))
  (fun i => ground 4 (pin-i).toNat) pin 154
def stage (a b : Bool) : Row := fun i => if i<pin then pad i else pattern pin (bits a b) i
def load (n : Nat) (a b : Bool) := Copper.stitch header (stage a b) 0 (opening n)

theorem appointment (n : Nat) :
    due n=20971776+8192*n ∧ due n=Pin.gate+8192*laps n := by
  unfold due opening laps
  rw [show Pin.gate=131328 by decide]
  omega

theorem stageTop (a b : Bool) : Top (stage a b) pin (bits a b) := by
  intro i
  rw [stage,if_neg (by omega)]
  exact top _ _ _

theorem ceiling (n : Nat) (a b : Bool) : Top (load n a b) 0 788609 := by
  intro i
  rw [load,Copper.upper _ _ _ _ _ (by omega)]
  exact top _ _ _

theorem prepared (n : Nat) (a b : Bool) : frame (load n a b) (opening n)=stage a b := by
  have loop (m : Nat) : Top (frame (load n a b) (rate*m)) 0 788609 := by
    induction m with
    | zero => rw [Nat.mul_zero,Ruler.origin];exact ceiling _ _ _
    | succ m ih =>
      rw [Nat.mul_succ,Ruler.add]
      have h := ih.run 256
      rw [Pin.returnWord.2.1] at h
      exact h
  have f : Top (frame (load n a b) (opening n)) 0 823095 := by
    rw [show opening n=rate*(512+32*laps n)+102 by unfold opening rate;omega,Ruler.add]
    have h := (loop (512+32*laps n)).run 102
    rwa [precursor] at h
  funext i
  by_cases l : i<0
  · exact Copper.lower _ _ _ _ _ l
  have e := (stageTop a b).higher 18
  rw [show pin+↑(18:Nat)=0 by decide,(operands _ _).1] at e
  rw [show i=0+↑i.toNat by omega,f,e]

theorem twoSites (n : Nat) (a b : Bool) (i : Int) (l : i≠pin+4) (m : i≠pin+6) :
    frame (load n a b) (opening n) i=frame (load n true true) (opening n) i := by
  rw [prepared,prepared]
  by_cases h : i<pin
  · rw [stage,stage,if_pos h,if_pos h]
  by_cases u : i<pin+7
  · rw [show i=pin+↑(i-pin).toNat by omega,stageTop,stageTop]
    exact literals a b ⟨(i-pin).toNat,by omega⟩ (by simp;omega) (by simp;omega)
  have f := (stageTop a b).higher 7
  have g := (stageTop true true).higher 7
  rw [show i=pin+↑(7:Nat)+↑(i-pin-7).toNat by omega,f,g,(operands _ _).2.2.2]

theorem atDue (n : Nat) (a b : Bool) : Top (frame (load n a b) (due n)) pin (result a b) := by
  rw [due,Ruler.add,prepared]
  exact (stageTop a b).run _

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
