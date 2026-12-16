import Rule30.PentaPrintSurface

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

open HiddenTile.Ivy.Fifo (line)

def trio (a b c : Bool) : Digit :=
  if a then (if b then (if c then 4 else 3) else 2) else if b then 1 else 0

def phase (x : Row) := trio (x 4) (x 5) (x 7)

theorem phaseRead (h : Packet.Has x 0 8 (packet s)) : phase x=s := by
  have bit (i : Nat) (l : i<8) : x (↑i)=(packet s).testBit i := by
    simpa using (h i l).symm
  change trio (x ↑(4:Nat)) (x ↑(5:Nat)) (x ↑(7:Nat))=s
  rw [bit 4 (by decide),bit 5 (by decide),bit 7 (by decide)]
  exact (show ∀q : Digit,trio ((packet q).testBit 4) ((packet q).testBit 5)
    ((packet q).testBit 7)=q by decide) s

def observe (P : Tape) (n : Nat) (x : Row) : Penta.State :=
  let z := start P n x
  ⟨phase (stepBy z (cost P*n)),harvest P z n⟩

theorem complete (P : Tape) (c : Penta.State) :
    observe P c.ones.length (seed P c.write c.ones)=Penta.turn P c := by
  rcases c with ⟨s,A⟩
  have h := turn P s A
  dsimp only [install] at h
  dsimp only [observe]
  rw [phaseRead h.2,h.1]



/-- A single Rule 30 row for the current generation. The next
generation would require another installation. -/
theorem generation (P : Tape) (w : Word) (t : Nat) :
    let c := Binary.read P w t
    observe P c.ones.length (seed P c.write c.ones)=
      Binary.read P w (t+(line (Binary.source P) w t).length) := by
  rw [Binary.generation]
  exact complete P _

private theorem addSite (x : Row) (a i : Int) (t : Nat) :
    run (fun j => x (j+a)) t i=run x t (i+a) := by
  simpa using Recurrent.translate x t (-a) i

theorem atLaunch (P : Tape) (n : Nat) (x : Row) (j : Nat) (i : Int) :
    stepBy (start P n x) j i =
    run x (196+39*(8+j)) (RelayGate.zero 196 (length P n)-18*↑(8+j:Nat)+i) := by
  unfold stepBy start RelayGate.board Recurrent.frame
  rw [addSite,←run_add]
  congr 1 <;> omega

theorem atOutput (P : Tape) (n : Nat) (x : Row) (j : Nat) :
    pulse (start P n x) j =
    run x (204+39*(8+j)) (RelayGate.zero 196 (length P n)-18*↑(8+j:Nat)-1) := by
  rw [physical]
  unfold start RelayGate.board
  rw [addSite,←run_add]
  congr 1 <;> omega


end Rule30.Penta.Print
