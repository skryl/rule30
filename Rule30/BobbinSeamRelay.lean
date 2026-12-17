import Rule30.BobbinSeamBank
import Rule30.ForwardLoomBobbinDuetReset

/-! Two newly generated phase-zero commands implement OR and AND before the bank is read. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

def returnAt (a b : Bool) (j : Nat) := (look 2 0 j (input a b)).getD []
def saved (a b : Bool) := (returnAt a b 235).tail

theorem fresh (a b : Bool) :
    line source (input a b) 235=(a || b)::saved a b ∧
    (line source (input a b) 240).head?=some (a && b) := by
  have u : look 2 0 235 (input a b)=some ((a || b)::saved a b) ∧
      look 2 0 240 (input a b)=some (returnAt a b 240) ∧
      (returnAt a b 240).head?=some (a && b) := by
    cases a <;> cases b <;> decide +kernel
  have x := look.correct (w:=input a b) (t:=0) rfl u.1
  have y := look.correct (w:=input a b) (t:=0) rfl u.2.1
  rw [Nat.zero_add] at x y
  exact ⟨x,by rw [y];exact u.2.2⟩

theorem reroute (a b c : Bool) (p : phase t=0)
    (e : line source w t=c::saved a b) :
    read w t=read (input c (a && b)) 235 := by
  rw [read,e,p,read,(fresh _ _).1]
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem redirected (a b c : Bool) (p : phase t=0)
    (e : line source w t=c::saved a b) :
    (∃i,line source w i=[]) ↔ (c ^^ (a && b))=true := by
  rw [Duet.rest w t,reroute a b c p e,←Duet.rest]
  exact (answer _ _).1

theorem earlyFlip (a b : Bool) (p : phase t=0)
    (e : line source w t=(!(a || b))::saved a b) :
    (∃i,line source w i=[]) ↔ (a ^^ b)=false := by
  rw [redirected a b _ p e]
  cases a <;> cases b <;> decide

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
