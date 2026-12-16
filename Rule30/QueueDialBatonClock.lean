import Rule30.PentaCordSeed
import Rule30.PentaDriveGlyph

/-! The Dwell half-row continues to supply low early controls. Every fifth late pin repeats. At each pin the natural input is accepted by the physical late command. -/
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

def turn (j : Nat) : Digit := ⟨j%5,by omega⟩
def phase (s : Digit) (j : Nat) := s+3*turn j

theorem rotate (h : Ready x s) (j : Nat) : Ready (stepBy x j) (phase s j) := by
  induction j with
  | zero =>
    have f : phase s 0=s := (by decide : ∀t:Digit,phase t 0=t) s
    rwa [Print.initial,f]
  | succ j ih =>
    have g : phase s (j+1)=Five.act false (phase s j) := by
      have f : turn (j+1)=turn j+1 := by apply Fin.ext;simp only [Fin.add_def,turn];omega
      rw [phase,f,phase]
      exact (by decide : ∀p q:Digit,p+3*(q+1)=Five.act false (p+3*q)) _ _
    rw [Print.split,g]
    exact (Cord.zero ih).next

theorem early (h : Ready x s) (j : Nat) : stepBy x j (-1)=false :=
  (Cord.zero (rotate h j)).command

theorem lamp (h : Ready x s) (j : Nat) :
    Rail.tap x j=dual (decide (phase s j=4)) := by
  have g := Cord.zero (rotate h j)
  rw [Rail.tap,pulse,Print.flash g,Rail.dark g]
  rfl

theorem normal (x : Row) (j : Nat) :
    Cord.step (stepBy x j) (.late (pulse x j))=stepBy x (j+1) := by
  have h₁ : Cord.second (stepBy x j) (.late (pulse x j))=run (stepBy x j) 8 := by
    funext i
    rw [Cord.second,Cord.set]
    split
    · rename_i e;rw [e];rfl
    rfl
  funext i
  rw [Print.split,Cord.step,h₁,←run_add]
  rfl

theorem accepted (h : Ready x s) (j : Nat) :
    Ready (stepBy x j) (phase s j) ∧
    Cord.step (stepBy x j) (.late (pulse x j))=stepBy x (j+1) ∧
    Print.phase (stepBy x (j+1))≠
      Print.phase (Cord.step (stepBy x j) (.late (!pulse x j))) := by
  have g := rotate h j
  refine ⟨g,normal x j,?_⟩
  have f : Ready (stepBy (stepBy x j) 1) (Five.act false (phase s j)) := (Cord.zero g).next
  have k := Cord.driven g (.late (!pulse x j))
  have d : pulse x j=Cord.beam false (phase s j) := Print.flash (Cord.zero g)
  rw [Print.split,Print.phaseRead f.data,Print.phaseRead k.data,d,Cord.actOn,
    if_neg (by simp : ¬(!Cord.beam false (phase s j))=Cord.beam false (phase s j))]
  exact Drive.different false _

end Rule30.Penta.Dial.Baton
