import Rule30.BobbinSeamContact

/-! The exact source, offset and destination of each of the three returned symbols. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

open Rotor.Front.Pair.Compass
open Queue.Binary (age body)
open Copper.GuardDuet (Board)
open QueueVeto.Frontier.Trace (edit)

variable (A : Hinge.Test) (u : Word) {i : Nat}


def originOr (a b : Bool) := if a then 75 else if b then 80 else 86
def originAnd (a b : Bool) := if a && b then 80 else if a || b then 86 else 94
def originXor (a b : Bool) := if a && b then 1899 else if a || b then 1864 else 1836
def indexXor (a b : Bool) := if a && b then 1 else if a || b then 2 else 4

def checkBirth (a b : Bool) (j r t : Nat) (d : Bool) : Bool :=
  match look 28 0 j (input a b) with
  | none => false
  | some v => v.head? == some true && (birth (phase j))[r]? == some d &&
      j+v.length+r == t

theorem checked (a b : Bool) (j r t : Nat) (d : Bool)
    (h : checkBirth a b j r t d) :
    Generated test [a,b] (command j) r (command t) d := by
  unfold checkBirth at h
  split at h
  · cases h
  next v e =>
    have l := look.correct (w:=input a b) (t:=0) rfl e
    rw [Nat.zero_add] at l
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    apply traceBirth
    · rw [command,installedInput,l]
      exact h.1.1
    · rw [command,aligned]
      exact h.1.2
    rw [command,command,installedInput,l]
    omega

theorem returnedOr (a b : Bool) :
    Generated test [a,b] (command (originOr a b)) 0 (command 235) (a || b) := by
  apply checked
  cases a <;> cases b <;> decide +kernel

theorem returnedAnd (a b : Bool) :
    Generated test [a,b] (command (originAnd a b)) 0 (command 240) (a && b) := by
  apply checked
  cases a <;> cases b <;> decide +kernel

theorem returnedXor (a b : Bool) :
    Generated test [a,b] (command (originXor a b)) (indexXor a b) (command tick) (a ^^ b) := by
  apply checked
  cases a <;> cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
