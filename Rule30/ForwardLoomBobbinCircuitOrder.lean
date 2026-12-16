import Rule30.ForwardLoomBobbinCircuitCell

namespace Rule30.ForwardLoom.Bobbin.Fifo.Action

open HiddenTile.Ivy.Fifo (Word line tick table takeOne)
open Rotor.Front.Pair.Compass
open Logic (Visit q)
variable {w : Word} {k s t : Nat}

def clockAt (w : Word) (k : Nat) := Queue.launch (3*k) (line source w k)

theorem forward (w : Word) (k : Nat) : clockAt w k<clockAt w (k+1) := by
  rw [clockAt,clockAt,tick,Nat.mul_succ]
  cases h : line source w k with
  | nil =>
    change Queue.launch _ []<Queue.launch _ []
    rw [Queue.vacant,Queue.vacant,Nat.pow_add]
    have := Nat.two_pow_pos (3*k)
    omega
  | cons b v =>
    have e := Queue.pop (3*k) b v
    have l := Queue.positive (3*k) b
    cases b
    · exact e ▸ Nat.lt_add_of_pos_right l
    change _<Queue.launch _ (v++table source k)
    rw [Queue.added];omega

theorem laterClock {i j : Nat} (w : Word) (h : i<j) :
    clockAt w i<clockAt w j := by
  induction h with
  | refl => exact forward w _
  | step _ ih => exact Nat.lt_trans ih (forward w _)

theorem laterVisit {i j : Nat} (h : i<j) (a : Visit w i s) (b : Visit w j t) :
    s<t := by
  have g := Nat.mul_lt_mul_of_pos_left (laterClock w h) (q.e.positive q.i)
  change q.P*Queue.launch _ _ < q.P*Queue.launch _ _ at g
  rw [←Logic.age a,←Logic.age b] at g
  omega

theorem sampleOrder {i j : Nat} (h : i<j) (a : Visit w i s) (b : Visit w j t) :
    sampleTime i s<sampleTime j t := by
  have g := laterVisit h a b
  have f := Nat.mul_le_mul_left q.P (Nat.pow_le_pow_right (show 2>0 by decide)
    (show 3*i≤3*j by omega))
  unfold sampleTime
  omega

theorem stampMono (w : Word) {i j : Nat} (h : i≤j) : stamp w i≤stamp w j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [stamp];omega

theorem increasingCells (u : Word) (gs : List Gate) (i j : Nat) (h : i<j)
    (l : j<(result u gs).length) :
    returnAt u gs i<returnAt u gs j := by
  obtain ⟨v,g⟩ := nextHead u gs i (by omega)
  have e : 0<(line source (board u gs) (returnAt u gs i)).length := by
    rw [g,List.length_append]
    cases (result u gs)[i] <;> exact Nat.add_pos_left (by decide) _
  have m := stampMono (board u gs) (show slot i+2+1≤slot j+2 by unfold slot;omega)
  rw [stamp] at m
  unfold returnAt at *
  omega

/-- A strictly ordered set of raw spacetime cells on a single
Rule 30 orbit. Each contains the next input or computed gate.
The external reader chooses these addresses. -/
theorem circuit (u : Word) (gs : List Gate) :
    ∃ date : Fin (result u gs).length → Nat,
      (∀ i, Visit (board u gs) (returnAt u gs i.val) (date i)) ∧
      (∀ i j, i.val<j.val →
        sampleTime (returnAt u gs i.val) (date i)<sampleTime (returnAt u gs j.val) (date j)) ∧
      ∀ i,rawSample (Logic.seed (board u gs)) (returnAt u gs i.val) (date i)=(result u gs)[i] := by
  let date (i : Fin (result u gs).length) := Classical.choose (returns u gs i.val i.isLt).1
  have seen (i : Fin (result u gs).length) :
      Visit (board u gs) (returnAt u gs i.val) (date i) :=
    (Classical.choose_spec (returns u gs i.val i.isLt).1).2
  exact ⟨date,seen,fun i j h => sampleOrder
    (increasingCells u gs i.val j.val h j.isLt) (seen i) (seen j),
    fun i => (returns u gs i.val i.isLt).2 _ (seen i)⟩

theorem singleDate (u : Word) (gs : List Gate) (i : Nat)
    (a : Visit (board u gs) (returnAt u gs i) s)
    (b : Visit (board u gs) (returnAt u gs i) t) : s=t :=
  Siren.unique (Queue.ready source _) a b

end Rule30.ForwardLoom.Bobbin.Fifo.Action
