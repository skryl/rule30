import Rule30.BobbinSeamChild

/-! One infinite chain traversing phases 4, 2, 0 creates an extra high on each return. -/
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


def twice (w : Word) (i : Nat) := child w (child w i 3) 1
def round (w : Word) (i : Nat) := child w (twice w i) 0
def spine (w : Word) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => round w (spine w i n)

structure Round (w : Word) (i j : Nat) : Prop where
  start : High w i 4
  toTwo : Child w i 3 (child w i 3)
  atTwo : High w (child w i 3) 2
  toZero : Child w (child w i 3) 1 (twice w i)
  atZero : High w (twice w i) 0
  toFour : Child w (twice w i) 0 j
  atFour : High w j 4
  wider : (read w i).ones.length<(read w j).ones.length

theorem High.round (h : High w i 4) : Round w i (Seam.round w i) := by
  have a := h.emit 3 rfl
  obtain ⟨b,c⟩ := a.descends (q:=2) h.stable rfl
  have d : Child w (child w i 3) 1 (twice w i) := b.emit 1 rfl
  obtain ⟨e,f⟩ := d.descends (q:=0) b.stable rfl
  have g : Child w (twice w i) 0 (Seam.round w i) := e.emit 0 rfl
  obtain ⟨z,r⟩ := g.descends (q:=4) e.stable rfl
  rw [h.phaseAt,if_pos rfl] at c
  exact ⟨h,a,b,d,e,g,z,by omega⟩

theorem Round.later (r : Round w i j) : i<j :=
  Nat.lt_trans r.toTwo.between.1 (Nat.lt_trans r.toZero.between.1 r.toFour.between.1)

theorem march (h : High w i 4) (n : Nat) :
    High w (spine w i n) 4 ∧
      (read w i).ones.length+n≤(read w (spine w i n)).ones.length ∧ i+n≤spine w i n := by
  induction n with
  | zero => exact ⟨h,Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    have s := ih.1.round
    have f := s.wider
    have v := s.later
    rw [spine]
    exact ⟨s.atFour,by omega,by omega⟩

theorem roundAt (h : High w i 4) (n : Nat) :
    Round w (spine w i n) (spine w i (n+1)) := (march h n).1.round

theorem spineLt (h : High w i 4) (l : n<m) :
    spine w i n<spine w i m := by
  induction m with
  | zero => omega
  | succ m ih =>
    have g := (roundAt h m).later
    by_cases t : n=m
    · rwa [t]
    exact Nat.lt_trans (ih (by omega)) g

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
