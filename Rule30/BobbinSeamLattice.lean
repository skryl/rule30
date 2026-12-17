import Rule30.BobbinSeamSpine

/-! Each extra phase-one high has a distinct infinite line of phase-one descendants. -/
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


def branch (w : Word) (i n : Nat) : Nat → Nat
  | 0 => child w (spine w i n) 2
  | k+1 => child w (branch w i n k) 2

theorem fork (h : High w i 4) (n : Nat) :
    Child w (spine w i n) 2 (branch w i n 0) := (march h n).1.emit 2 rfl

theorem branchHigh (h : High w i 4) (n k : Nat) :
    High w (branch w i n k) 1 := by
  induction k with
  | zero => exact ((fork h n).descends (march h n).1.stable rfl).1
  | succ k ih => exact ((ih.emit 2 rfl).descends ih.stable rfl).1

theorem self (h : High w i 4) (n k : Nat) :
    Child w (branch w i n k) 2 (branch w i n (k+1)) := (branchHigh h n k).emit 2 rfl

theorem branchAfter (h : High w i 4) (n k : Nat) :
    spine w i n<branch w i n k := by
  induction k with
  | zero => exact (fork h n).between.1
  | succ k ih => exact Nat.lt_trans ih (self h n k).between.1

theorem apart (h : High w i 4) (n m k : Nat) :
    spine w i n≠branch w i m k := by
  intro e
  have a := (march h n).1.phaseAt
  rw [e,(branchHigh h m k).phaseAt] at a
  contradiction

theorem distinct (h : High w i 4) {l : Nat} (e : branch w i n k=branch w i m l) :
    n=m ∧ k=l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero =>
      have a := fork h n
      rw [e] at a
      have r := (a.unique (fork h m)).1
      rcases Nat.lt_trichotomy n m with d|d|d
      · exact False.elim ((Nat.ne_of_lt (spineLt h d)) r)
      · exact ⟨d,rfl⟩
      exact False.elim ((Nat.ne_of_lt (spineLt h d)) r.symm)
    | succ l =>
      have a := fork h n
      rw [e] at a
      exact False.elim (apart h n m l (a.unique (self h m l)).1)
  | succ k ih =>
    have a := self h n k
    rw [e] at a
    cases l with
    | zero => exact False.elim (apart h m n k (a.unique (fork h m)).1.symm)
    | succ l =>
      have z := ih (a.unique (self h m l)).1
      exact ⟨z.1,congrArg Nat.succ z.2⟩

theorem waitBound (h : High w i 4) (n : Nat) (l : spine w i n≤j)
    (c : Child w j k m) :
    j+(read w i).ones.length+n≤m := by
  have d := (march h n).2.1
  have b := ((march h n).1.stable.later l).2
  have a := size w j
  have e := c.between.2.1
  unfold Pops.frontier at e
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
