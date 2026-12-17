import Rule30.TrackQuorumBankRecover
import Rule30.TrackBeaconExtent

/-! An exact predictor on arbitrary finite western edits cannot even
have bounded memory on the unedited *divergent CM2 inputs* alone. -/
namespace Rule30.TrackQuorum.Bank.Cost
open Rotor.Front.Pair.Compass
open Pulse (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def increase (w : Nat → Word) : Nat → Nat
  | 0 => 0
  | n+1 => (w (increase w n)).length+1

theorem larger (w : Nat → Word) (g : ∀r,r≤(w r).length) (i j : Nat) (l : i<j) :
    (w (increase w i)).length<(w (increase w j)).length := by
  induction j with
  | zero => omega
  | succ j ih =>
    have y := g (increase w (j+1))
    rw [increase] at y
    by_cases h : i=j
    · subst i
      exact y
    exact Nat.lt_trans (ih (by omega)) y

variable {α : Type} {m : Meter α} {p : CTS.Program} {z : Word} {lag : Nat}

theorem family (h : Exact m (board p z) lag) (w : Nat → Word) (g : ∀r,r≤(w r).length)
    (k : Nat) : ∃T,k≤T ∧ ∀pool : List α,
      (∀i,memory m (board p (w i)) T∈pool) → k<pool.length := by
  classical
  let n := k+(w (increase w k)).length
  have large : k≤date p n := by
    have a := tick p n
    have b := TrackQuorum.bound p (3*n)
    unfold n at *
    omega
  have l (j : Nat) (a : j≤k) : (w (increase w j)).length≤n := by
    by_cases e : j=k
    · subst j;unfold n;omega
    have b := larger w g j k (by omega)
    unfold n
    omega
  refine ⟨date p n,large,fun pool v => ?_⟩
  apply Nat.lt_of_not_le
  intro d
  obtain ⟨i,j,r,b,e⟩ := DFA.Predict.duplicate
    (fun i => memory m (board p (w (increase w i))) (date p n)) d (fun i _ => v _)
  have f := recover h e
  rw [List.take_of_length_le (l i (by omega)),List.take_of_length_le (l j b)] at f
  exact Nat.ne_of_lt (larger w g i j r) (congrArg List.length f)

def forever : Two.CM.Table := [.incY,.decY 0]
def begin (n : Nat) : Two.CM.State := ⟨0,n,0⟩

theorem loop (n : Nat) : ¬Two.CM.Terminates forever (begin n) := by
  rw [←Two.CM.partialRun]
  rintro ⟨k,h⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact (by decide : ¬2≤0) h
    | 1 => exact (by decide : ¬2≤1) h
    | k+2 => exact ih k (by omega) h

theorem fixed (h : Exact m (board Track.Fixed.source z) lag) (k : Nat) :
    ∃T,k≤T ∧ ∀pool : List α,
      (∀q s,¬Two.CM.Terminates q s → memory m (Track.Fixed.encoding.row
        (Track.Fixed.input (Two.CM.program q) (Two.CM.start q s))) T∈pool) →
      k<pool.length := by
  let w := fun n => Track.Fixed.input (Two.CM.program forever) (Two.CM.start forever (begin n))
  obtain ⟨T,l,d⟩ := family h w
    (fun n => TrackBeacon.Extent.fixed (Two.CM.program forever) (Two.CM.start forever (begin n))) k
  exact ⟨T,l,fun pool a => d pool (fun n => a forever (begin n) (loop n))⟩

theorem twin (h : Exact m (board Track.Twin.Fixed.program z) lag) (k : Nat) :
    ∃T,k≤T ∧ ∀pool : List α,
      (∀q s,¬Two.CM.Terminates q s → memory m
        (Track.Twin.Fixed.row (Two.CM.program q) (Two.CM.start q s)) T∈pool) →
      k<pool.length := by
  let w := fun n => Track.Twin.Fixed.seed (Two.CM.program forever) (Two.CM.start forever (begin n))
  obtain ⟨T,l,d⟩ := family h w
    (fun n => TrackBeacon.Extent.small (Two.CM.program forever) (Two.CM.start forever (begin n))) k
  exact ⟨T,l,fun pool a => d pool (fun n => a forever (begin n) (loop n))⟩

end Rule30.TrackQuorum.Bank.Cost
