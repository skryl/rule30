import Rule30.TrackAriaEdge

namespace Rule30.TrackAria
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000

def sorted (Z : Dates) (i : Nat) := stamp (i/3) (Z (i/3)) (i%3)

structure Regular (Z : Dates) : Prop where
  floor : ∀k,rank k≤Z k
  grow : ∀k,8*Z k≤Z (k+1)

theorem aligned (k z i : Nat) : blockTime∣stamp k z i := by
  have c : blockTime∣beginAt z := Nat.dvd_trans (Nat.dvd_mul_left _ (7*2^40))
    (Nat.dvd_mul_right _ _)
  rcases eitherDate k z i with a|a|a <;> rw [a] <;>
    exact Nat.dvd_add c (Nat.dvd_mul_left _ _)

theorem inner {k z : Nat} (a : rank k≤z) :
    stamp k z 0<stamp k z 1 ∧ stamp k z 1<stamp k z 2 := by
  rw [first,second,third]
  have p := positive k
  have h : reset z<flight k z := by unfold reset flight ratio blockTime;omega
  have b : reset z<drift z := by unfold reset drift blockTime;omega
  have q : flight k z<drift z ∨ drift z<flight k z := by
    rw [earlier,later];exact Classical.em _ |>.symm
  omega

variable {Z : Dates} (v : Regular Z)

theorem point (Z : Dates) (k : Nat) {i : Nat} (h : i<3) :
    sorted Z (3*k+i)=stamp k (Z k) i := by
  rw [sorted,show (3*k+i)/3=k by omega,show (3*k+i)%3=i by omega]

theorem start (Z : Dates) (k : Nat) : sorted Z (3*k)=reset (Z k) := by
  rw [sorted,show (3*k)/3=k by omega,show (3*k)%3=0 by omega,first]

include v in
theorem room (k i : Nat) : stamp k (Z k) i+19<beginAt (Z (k+1)) := by
  have a := (bounds (v.floor k) (eitherDate k (Z k) i)).2
  have b : 8*beginAt (Z k)≤beginAt (Z (k+1)) := by
    rw [beginAt,beginAt,Nat.mul_left_comm];exact Nat.mul_le_mul_left _ (v.grow _)
  omega

include v in
theorem ordered (i : Nat) : sorted Z i<sorted Z (i+1) := by
  have t := inner (v.floor (i/3))
  by_cases h : i%3=2
  · have a := room v (i/3) 2
    rw [show i+1=3*(i/3+1) by omega,start,sorted,h]
    unfold reset;omega
  rw [sorted,sorted,show (i+1)/3=i/3 by omega,show (i+1)%3=i%3+1 by omega]
  rcases show i%3=0 ∨ i%3=1 by omega with e|e
  · rw [e];exact t.1
  rw [e];exact t.2

include v in
theorem schedule : Schedule (sorted Z) := ⟨fun _ => aligned _ _ _,ordered v⟩

end Rule30.TrackAria
