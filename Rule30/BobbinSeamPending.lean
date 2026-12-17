import Rule30.BobbinSeamLattice

/-! Arbitrarily many distinct descendants are pending together at a single launch. -/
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


def Pending (w : Word) (s j : Nat) := s≤j ∧ j<Pops.frontier w s ∧
    (line source w s)[j-s]?=some true

theorem awaitHigh (h : High w j p) (a : t≤j) (b : j<Pops.frontier w t) :
    Pending w t j := by
  refine ⟨a,b,?_⟩
  unfold Pops.frontier at b
  have g : j-t<(line source w t).length := by omega
  have z := List.take_append_drop (j-t) (line source w t)
  rw [List.drop_eq_getElem_cons g] at z
  have d := sweep z.symm
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt g),Nat.add_sub_of_le a] at d
  have q := h.head
  rw [d,List.cons_append,List.head?_cons] at q
  rw [List.getElem?_eq_getElem g,q]

theorem waiting (h : High w i 4) (n : Nat) (l : spine w i n<t) :
    ∃ k,Pending w t (branch w i n k) := by
  by_cases g : t≤branch w i n 0
  · exact ⟨0,awaitHigh (branchHigh h n 0) g
      (Nat.lt_of_lt_of_le (fork h n).between.2.2 (Pops.frontier.mono w l))⟩
  have z (k : Nat) : k≤branch w i n k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := (self h n k).between.1;omega
  have e := z t
  obtain ⟨k,d,p⟩ := crosses (f:=branch w i n) (n:=t-1) (k:=t) (by omega) (by omega)
  exact ⟨k+1,awaitHigh (branchHigh h n (k+1)) (by omega)
      (Nat.lt_of_lt_of_le (self h n k).between.2.2 (Pops.frontier.mono w (by omega)))⟩

theorem together (h : High w i 4) (m : Nat) (l : spine w i m≤t) :
    ∀ n,n<m → ∃ k,Pending w t (branch w i n k) := fun _ b =>
  waiting h _ (Nat.lt_of_lt_of_le (spineLt h b) l)

theorem independent (h : High (A.input u) i 4) {l : Nat}
    (c : Pending (A.input u) t (branch (A.input u) i n k))
    (d : Pending (A.input u) t (branch (A.input u) i m l)) (v : n≠m) :
    site A u t (branch (A.input u) i n k-t)≠site A u t (branch (A.input u) i m l-t) := by
  have b : branch (A.input u) i n k≠branch (A.input u) i m l :=
    fun e => v (distinct h e).1
  have p := c.1
  have q := d.1
  have f : t+1+(branch (A.input u) i n k-t)≠t+1+(branch (A.input u) i m l-t) := by omega
  unfold site tap Board.point
  rcases Nat.lt_or_gt_of_ne f with r|r
  · have := (Hinge.rig A u).baseClock.decreasing r;omega
  have := (Hinge.rig A u).baseClock.decreasing r;omega

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
