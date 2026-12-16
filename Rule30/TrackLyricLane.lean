import Rule30.TrackLyricCalendar

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackAria (S ratio rank period beginAt camera)

abbrev Lane := Nat → Option Nat

def Allowed (r c : Nat) :=
  start r<c ∧ c<finish r ∧ blockTime∣c ∧ c%7=3

def Proper (L : Lane) := ∀r c,L r=some c → Allowed r c

def Early (L : Lane) (r : Nat) := ∃c,L r=some c ∧ c<gate r

def length (x : Option Nat) := if x.isSome then 4 else 3

def stampAt (a b q : Nat) (x : Option Nat) (j : Nat) :=
  if j=0 then a else
  match x with
  | none => if j=1 then b else q
  | some c =>
    if j=1 then min b c else if j=2 then max b c else q

def stamp (r : Nat) := stampAt (start r) (gate r) (finish r)

def Event (L : Lane) (r t : Nat) :=
  t=start r ∨ t=gate r ∨ t=finish r ∨ L r=some t

theorem covered (a b q t : Nat) (x : Option Nat) :
    (t=a ∨ t=b ∨ t=q ∨ x=some t) ↔ ∃j,j<length x ∧ stampAt a b q x j=t := by
  cases x with
  | none =>
    simp only [reduceCtorEq,or_false]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,by simp [length],by simp [stampAt]⟩
      · exact ⟨1,by simp [length],by simp [stampAt]⟩
      exact ⟨2,by simp [length],by simp [stampAt]⟩
    rintro ⟨j,h,rfl⟩
    change j<3 at h
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> simp [stampAt]
  | some c =>
    simp only [Option.some.injEq]
    constructor
    · rintro (rfl|rfl|rfl|e)
      · exact ⟨0,by simp [length],by simp [stampAt]⟩
      · rcases Nat.le_total t c with g|g
        · exact ⟨1,by simp [length],by simp [stampAt,Nat.min_eq_left g]⟩
        exact ⟨2,by simp [length],by simp [stampAt,Nat.max_eq_left g]⟩
      · exact ⟨3,by simp [length],by simp [stampAt]⟩
      subst t
      rcases Nat.le_total b c with g|g
      · exact ⟨2,by simp [length],by simp [stampAt,Nat.max_eq_right g]⟩
      exact ⟨1,by simp [length],by simp [stampAt,Nat.min_eq_right g]⟩
    rintro ⟨j,h,rfl⟩
    change j<4 at h
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp [stampAt] <;> omega

theorem covers (L : Lane) (r t : Nat) :
    Event L r t ↔ ∃j,j<length (L r) ∧ stamp r (L r) j=t := covered _ _ _ _ _

theorem inside {L : Lane} (v : Proper L) {r t : Nat} (e : Event L r t) :
    start r≤t ∧ t≤finish r ∧ blockTime∣t := by
  obtain ⟨a,b,d⟩ := separated r
  obtain ⟨x,y,z⟩ := aligned r
  rcases e with l|l|l|e
  · rw [l];exact ⟨Nat.le_refl _,by omega,x⟩
  · rw [l];exact ⟨by omega,by omega,y⟩
  · rw [l];exact ⟨by omega,Nat.le_refl _,z⟩
  obtain ⟨m,n,o,_⟩ := v r t e
  exact ⟨by omega,by omega,o⟩

end Rule30.TrackLyric
