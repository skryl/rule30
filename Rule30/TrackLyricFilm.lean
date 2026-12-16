import Rule30.TrackLyricCursor

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackAria (S ratio rank period beginAt)

def input (L : Lane) (r t : Nat) :=
  t == start r+19 || t == gate r+19 || t == finish r+19 ||
    (L r).any (fun c => t==c+19)

def receive (L : Lane) (t : Nat) := (List.range (t+1)).any (fun r => input L r t)

def movie (x : Row) (L : Lane) : Film
  | 0 => x
  | t+1 =>
    let y := movie x L t
    Rule30.step (if receive L t then Strike.pin y true else y)

theorem issued {L : Lane} {r t : Nat} :
    input L r t=true ↔ ∃s,Event L r s ∧ s+19=t := by
  simp only [input,Bool.or_eq_true,beq_iff_eq,Event]
  cases h : L r with
  | none =>
    simp only [Option.any,Bool.false_eq_true,or_false,reduceCtorEq]
    constructor
    · rintro ((e|e)|e)
      · exact ⟨_,.inl rfl,e.symm⟩
      · exact ⟨_,.inr (.inl rfl),e.symm⟩
      exact ⟨_,.inr (.inr rfl),e.symm⟩
    rintro ⟨s,b,e⟩;omega
  | some c =>
    simp only [Option.any,Option.some.injEq,beq_iff_eq]
    constructor
    · rintro (((e|e)|e)|e)
      · exact ⟨_,.inl rfl,e.symm⟩
      · exact ⟨_,.inr (.inl rfl),e.symm⟩
      · exact ⟨_,.inr (.inr (.inl rfl)),e.symm⟩
      exact ⟨_,.inr (.inr (.inr rfl)),e.symm⟩
    rintro ⟨s,b,e⟩;omega

variable {L : Lane} (v : Proper L)

include v in
theorem incoming (t : Nat) : receive L t=Strike.arrival (train L) t := by
  apply Bool.eq_iff_iff.mpr
  simp only [receive,Strike.arrival,List.any_eq_true,List.mem_range,issued,beq_iff_eq]
  constructor
  · rintro ⟨_,_,s,a,e⟩
    obtain ⟨i,b⟩ := reaches a
    have f : Strike.date (train L) i=t := by unfold Strike.date;omega
    have h := Strike.floorDate (schedule v) i
    exact ⟨i,by omega,f⟩
  rintro ⟨i,h,e⟩
  have := (legal L i).1
  exact ⟨_,by omega,_,actual L i,by unfold Strike.date at e;omega⟩

include v in
theorem singleFilm (x : Row) : movie x L=Strike.drive x (train L) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [movie,Strike.drive,ih,incoming v]

include v in
theorem allTicks {x : Row} (g : Strike.Base x 0) (t : Nat) :
    Strike.alarm.fires (movie x L t) ↔
      ∃i,(Early L (cursor L i).1 ∧ (cursor L i).2<2) ∧ t=train L (i+1)+978 := by
  rw [singleFilm v,Strike.allTicks (schedule v) g]
  constructor
  · rintro ⟨i,e,h⟩
    cases i with
    | zero =>
      have r : train L 0=start 0 := by simp [train,atPoint,cursor,stamp,stampAt]
      rw [Strike.prior,r,good,(residues _).1] at h
      omega
    | succ i => exact ⟨i,(verdict v i).mp h,e⟩
  rintro ⟨i,a,e⟩
  exact ⟨i+1,e,(verdict v i).mpr a⟩

end Rule30.TrackLyric
