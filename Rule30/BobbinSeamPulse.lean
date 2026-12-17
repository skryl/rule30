import Rule30.BobbinSeamAll

/-! A raw moving-column pulse between consecutive launches, with a matching lower bound on its duration. -/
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


def Pulse (i r : Nat) : Prop :=
  ∃ t,Hinge.time A u i<t ∧ t<Hinge.time A u (i+1) ∧
    Rightmost (Hinge.view A u (i+1)) (frame A u t) ((Hinge.rig A u).baseClock.tap r)

theorem pulse (a : Hinge.active A u (i+1)) (r : Nat) (h : 0<r) :
    Pulse A u i r ↔ Hinge.time A u i+(Hinge.rig A u).rate*2^r<Hinge.time A u (i+1) := by
  rw [Pulse,←atTime _ _ a]
  exact rawWidth _ _ _ _ _ h

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
