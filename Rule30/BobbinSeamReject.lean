import Rule30.BobbinSeamPending

/-! The growing arm of the XOR test supplies the phase-four ancestor. -/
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


def pause (a : Bool) := if a then 1 else 51
def ancestor (a : Bool) := command tick+pause a

theorem seedHigh (a : Bool) :
    High (test.input [a,a]) (ancestor a) 4 ∧
    (read (test.input [a,a]) (ancestor a)).ones.length=(if a then 2 else 18) := by
  have root : Stable (test.input [a,a]) (command tick) := by
    rw [Stable,read,command,installedInput,aligned,observed]
    cases a <;> decide +kernel
  have f := (root.later (Nat.le_add_right _ (pause a))).1
  let v := (look 2 3 (pause a) (decision a a)).getD []
  have h : look 2 3 (pause a) (decision a a)=some v ∧ v.head?=some true ∧
      (scan 4 v).ones.length=(if a then 2 else 18) := by
    unfold v
    cases a <;> decide +kernel
  have z : line source (test.input [a,a]) (ancestor a)=v := by
    apply look.shift (w':=decision a a) (d:=3) (k:=pause a) (t:=command tick)
    · rw [command,aligned];rfl
    · rw [command,installedInput,observed]
    exact h.1
  have q : phase (ancestor a)=4 := by
    rw [ancestor,command,Nat.add_assoc,aligned]
    cases a <;> rfl
  exact ⟨⟨f,by rw [z];exact h.2.1,q⟩,by rw [read,q,z];exact h.2.2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
