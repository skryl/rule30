import Rule30.TrackAriaOrder

namespace Rule30.TrackAria
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000

theorem residues (k z : Nat) :
    reset z%7=6 ∧ flight k z%7=5 ∧ drift z%7=1 := by
  simp only [reset,flight,drift,beginAt,S,blockTime,ratio]
  omega

theorem slots (k z : Nat) :
    (stamp k z 0%7=6) ∧
    (crosses k z → stamp k z 1%7=1 ∧ stamp k z 2%7=5) ∧
    (¬crosses k z → stamp k z 1%7=5 ∧ stamp k z 2%7=1) := by
  rw [first,second,third]
  obtain ⟨a,b,c⟩ := residues k z
  refine ⟨a,?_,?_⟩
  · intro v
    have f := Nat.le_of_lt ((earlier k z).mpr v)
    rw [Nat.min_eq_right f,Nat.max_eq_left f]
    exact ⟨c,b⟩
  intro v
  have f := Nat.le_of_lt ((later k z).mpr v)
  rw [Nat.min_eq_left f,Nat.max_eq_right f]
  exact ⟨b,c⟩

variable {Z : Dates} (v : Regular Z)

include v in
theorem outcome (k : Nat) :
    let d := sorted Z
    (good (d (3*k+1)-d (3*k)) ↔ crosses k (Z k)) ∧
    (good (d (3*k+2)-d (3*k+1)) ↔ crosses k (Z k)) ∧
    (good (d (3*(k+1))-d (3*k+2)) ↔ crosses k (Z k)) := by
  have a := ordered v (3*k)
  have b := ordered v (3*k+1)
  have c := ordered v (3*k+2)
  rw [show 3*k+2+1=3*(k+1) by omega] at c
  dsimp only
  have e : sorted Z (3*k)=stamp k (Z k) 0 := (start Z k).trans (first k _).symm
  have f : sorted Z (3*(k+1))%7=6 := by rw [start];exact (residues 0 _).1
  have j := point Z k (i:=1) (by decide)
  have m := point Z k (i:=2) (by decide)
  rw [show 3*k+1+1=3*k+2 by omega] at b
  rw [e,j] at a
  rw [j,m] at b
  rw [m] at c
  rw [e,j,m]
  obtain ⟨r,w,s⟩ := slots k (Z k)
  by_cases l : crosses k (Z k)
  · obtain ⟨i,t⟩ := w l
    simp only [l,iff_true,good]
    omega
  obtain ⟨i,t⟩ := s l
  simp only [l,iff_false,good]
  omega

theorem silentFirst (Z : Dates) : ¬good (sorted Z 0) := by
  rw [show 0=3*0 by decide,start]
  unfold good
  rw [(residues 0 _).1]
  decide

end Rule30.TrackAria
