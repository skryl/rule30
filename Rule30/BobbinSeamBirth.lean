import Rule30.BobbinSeamWire

/-! Trace a symbol from a specific high command to its scheduled head at the stated index. -/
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


structure Generated (j r t : Nat) (d : Bool) : Prop where
  producer : Hinge.Command A u j (phase j) true (birth (phase j))
  child : (birth (phase j))[r]?=some d
  address : j+(line source (A.input u) j).length+r=t
  delay : j<t
  link : Wire A u (j+1) (t-(j+1)) d

theorem traceBirth {d : Bool} {r : Nat}
    (h : (line source (A.input u) j).head?=some true)
    (e : (birth (phase j))[r]?=some d)
    (l : j+(line source (A.input u) j).length+r=t) :
    Generated A u j r t d := by
  cases g : line source (A.input u) j with
  | nil => rw [g] at h; cases h
  | cons b v =>
    rw [g,List.length_cons] at l
    rw [g,List.head?_cons,Option.some.injEq] at h
    subst b
    have s : line source (A.input u) (j+1)=v++birth (phase j) :=
      (advance (m:=0) (v:=v) g).2.1
    refine ⟨Hinge.command _ _ (alive _ _ g) rfl (by rw [g];rfl) rfl,e,?_,by omega,?_⟩
    · rw [g,List.length_cons,l]
    apply addressed
    rw [s,List.getElem?_append_right (by omega),show t-(j+1)-v.length=r by omega,e]

theorem Generated.input {d : Bool} {r : Nat}
    (g : Generated A u j r t d) :
    Hinge.Command A u t (phase t) d (birth (phase t)) := by
  have w := g.link.scheduled
  rwa [Nat.add_sub_of_le g.delay] at w

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
