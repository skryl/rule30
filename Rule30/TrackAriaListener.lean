import Rule30.TrackAriaResidue

namespace Rule30.TrackAria
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000

/-- A pin event is a union of three clocks, never a sorted appointment. -/
def input (Z : Dates) (k t : Nat) :=
  let z := Z k
  t == reset z+19 || t == flight k z+19 || t == drift z+19

def receive (Z : Dates) (t : Nat) := (List.range (t+1)).any (fun k => input Z k t)

def movie (x : Row) (Z : Dates) : Film
  | 0 => x
  | t+1 =>
    let y := movie x Z t
    Rule30.step (if receive Z t then Strike.pin y true else y)

theorem issued {Z : Dates} {k t : Nat} :
    input Z k t=true ↔ ∃i,i<3 ∧ Strike.date (sorted Z) (3*k+i)=t := by
  rw [input]
  simp only [Bool.or_eq_true,beq_iff_eq]
  constructor
  · intro a
    have v : Edge k (Z k) (t-19) := by unfold Edge;omega
    obtain ⟨i,h,f⟩ := (covers _ _ _).mp v
    refine ⟨i,h,?_⟩
    rw [Strike.date,point Z k h,f];omega
  rintro ⟨i,h,rfl⟩
  rw [Strike.date,point Z k h]
  have a := eitherDate k (Z k) i
  unfold Edge at a;omega

variable {Z : Dates} (v : Regular Z)

include v in
theorem incoming (t : Nat) : receive Z t=Strike.arrival (sorted Z) t := by
  apply Bool.eq_iff_iff.mpr
  simp only [receive,Strike.arrival,List.any_eq_true,List.mem_range,issued,beq_iff_eq]
  constructor
  · rintro ⟨k,_,i,_,rfl⟩
    exact ⟨_,Nat.lt_succ_of_le (Strike.floorDate (schedule v) _),rfl⟩
  rintro ⟨j,h,e⟩
  exact ⟨j/3,by omega,j%3,by omega,by rw [show 3*(j/3)+j%3=j by omega,e]⟩

include v in
theorem singleFilm (x : Row) : movie x Z=Strike.drive x (sorted Z) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [movie,Strike.drive,ih,incoming v]

include v in
theorem verdict (i : Nat) :
    good (Strike.prior (sorted Z) (i+1)) ↔ crosses (i/3) (Z (i/3)) := by
  rw [Strike.prior,Meter.distance]
  obtain ⟨a,b,c⟩ := outcome v (i/3)
  by_cases h : i%3=0
  · rwa [show 3*(i/3)=i by omega] at a
  by_cases w : i%3=1
  · rwa [show 3*(i/3)+2=i+1 by omega,show 3*(i/3)+1=i by omega] at b
  rwa [show 3*(i/3+1)=i+1 by omega,show 3*(i/3)+2=i by omega] at c

include v in
theorem allTicks {x : Row} (g : Strike.Base x 0) (t : Nat) :
    Strike.alarm.fires (movie x Z t) ↔
      ∃i,crosses (i/3) (Z (i/3)) ∧ t=sorted Z (i+1)+978 := by
  rw [singleFilm v,Strike.allTicks (schedule v) g]
  constructor
  · rintro ⟨i,e,h⟩
    cases i with
    | zero => exact False.elim (silentFirst Z h)
    | succ i => exact ⟨i,(verdict v i).mp h,e⟩
  rintro ⟨i,a,e⟩
  exact ⟨i+1,e,(verdict v i).mpr a⟩

end Rule30.TrackAria
