import Rule30.BobbinSeamWide

/-! The very same newborn-tap diagnostic reaches the raw station crossing. -/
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


theorem atPin (e : i+k=Hinge.launch A u) :
    flipRaw A u i k=Hinge.flip A u (Hinge.date A u i) := by
  have z : tap A u i k=(Hinge.rig A u).pin := by
    rw [rank,e]
    rfl
  rw [flipRaw,site,z]
  rfl

theorem toContact (e : i+k=Hinge.launch A u) :
    let b := Hinge.rig A u
    let z := b.point b.visit b.pin
    run (Hinge.row A u) (Hinge.crossing A u) z=(!A.accept u) ∧
      flipRaw A u i k (Hinge.crossing A u) z=A.accept u := by
  refine ⟨(Hinge.firstContact _ _).2.2.2,?_⟩
  dsimp only
  have a : Hinge.active A u (Hinge.launch A u) := Hinge.before _ _ (Nat.le_succ _)
  have b : Hinge.active A u i := fun j h => a j (by omega)
  have t := Hinge.times A u
  dsimp only at t
  have d : Hinge.date A u i≤Hinge.date A u (Hinge.launch A u) := by
    cases k with
    | zero => rw [←e,Nat.add_zero]; exact Nat.le_refl _
    | succ k => exact Nat.le_of_lt ((Hinge.rig A u).orderedAt a (by omega))
  have l := when A u b
  rw [atPin _ _ e,Hinge.translated _ _ _ (by omega),Hinge.crossing,Nat.add_sub_of_le (by omega)]
  have r := Bool.eq_not_of_ne ((Hinge.rig A u).displaced
    (Hinge.date A u i) (Hinge.rig A u).visit (by omega)).1
  rw [Board.crossing,Board.bad,(Hinge.labels _ _).1,Bool.not_not] at r
  exact r

theorem Generated.contact {r : Nat} {d : Bool}
    (g : Generated A u j r (Hinge.launch A u) d) :
    let b := Hinge.rig A u
    let z := b.point b.visit b.pin
    run (Hinge.row A u) (Hinge.crossing A u) z=(!A.accept u) ∧
      flipRaw A u (j+1) (Hinge.launch A u-(j+1)) (Hinge.crossing A u) z=A.accept u :=
  toContact _ _ (Nat.add_sub_of_le g.delay)

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
