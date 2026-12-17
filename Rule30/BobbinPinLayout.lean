import Rule30.BobbinPinTemplate

/-! Only two adjacent literal inputs vary one tick before the output reaches the panel. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def rate := 256
def openAt := 131327
def gate := openAt+1
def trigger := gate+2
def level : Int := -10
def pin : Int := -9
def port : Int := level-3-31+↑trigger
def count := trigger+130009
def base := port-41*↑count
def due := trigger+(72+129*count)

def pattern (d : Int) (n : Nat) : Row := fun i => n.testBit (i-d).toNat
def header := pattern 0 788609
def pad := Copper.stitch (fun _ => true) (strip (level-3)) level 1
def stage (a b : Bool) : Row := fun i => if i<pin then pad i else pattern pin (bits a b) i
def load (a b : Bool) := Copper.stitch header (stage a b) 0 openAt

theorem top (d : Int) (n : Nat) : Top (pattern d n) d n := by
  intro i
  rw [pattern,show (d+↑i-d).toNat=i by omega]

theorem stageTop (a b : Bool) : Top (stage a b) pin (bits a b) := by
  intro i
  rw [stage,if_neg (by omega)]
  exact top _ _ _

theorem ceiling (a b : Bool) : Top (load a b) 0 788609 := by
  intro i
  rw [load,Copper.upper _ _ _ _ _ (by omega)]
  exact top _ _ _

theorem firstReturn (a b : Bool) : Top (frame (load a b) openAt) 0 784254 := by
  have loop (n : Nat) : Top (frame (load a b) (rate*n)) 0 788609 := by
    induction n with
    | zero => rw [Nat.mul_zero,Ruler.origin];exact ceiling _ _
    | succ n ih =>
      rw [Nat.mul_succ,Ruler.add]
      have h := ih.run 256
      rw [returnWord.2.1] at h
      exact h
  rw [show openAt=rate*512+255 by decide,Ruler.add]
  have h := (loop 512).run 255
  rwa [returnWord.2.2] at h

theorem prepared (a b : Bool) : frame (load a b) openAt=stage a b := by
  funext i
  by_cases l : i<0
  · exact Copper.lower _ _ _ _ _ l
  have e := (stageTop a b).higher 9
  rw [show pin+↑(9:Nat)=0 by decide,(upperWord _ _).1] at e
  have d := Int.toNat_of_nonneg (show 0≤i by omega)
  rw [show i=0+↑i.toNat by omega,firstReturn,e]

theorem literal (a b : Bool) :
    let z := frame (load a b) openAt
    z level=true ∧ z pin=true ∧ z (pin+1)=(!a) ∧ z (pin+2)=(!b) := by
  simp only [prepared]
  have h := stageTop a b
  have r := (upperWord a b).2.2
  refine ⟨?_,(h 0).trans r.1,(h 1).trans r.2.1,(h 2).trans r.2.2⟩
  rw [stage,if_pos (by decide : level<pin)]
  exact Copper.upper _ _ _ _ _ (Int.le_refl _)

theorem twoSites (a b c d : Bool) (i : Int) (l : i≠pin+1) (m : i≠pin+2) :
    frame (load a b) openAt i=frame (load c d) openAt i := by
  rw [prepared,prepared]
  by_cases h : i<pin
  · rw [stage,stage,if_pos h,if_pos h]
  by_cases u : i=pin
  · subst i
    rw [←prepared,←prepared,(literal _ _).2.1,(literal _ _).2.1]
  have x : bits a b >>> 3=bits c d >>> 3 := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  have f := (stageTop a b).higher 3
  have g := (stageTop c d).higher 3
  rw [show i=pin+↑(3:Nat)+↑(i-pin-3).toNat by omega,f,g,x]

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
