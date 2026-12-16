import Rule30.TrackAriaEncoding

namespace Rule30.TrackAria
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackDuet (offset mismatch Tail find found base shift site ray read)

open TrackDuet (edge tape Stop)

def signalTimes (P : CTS.Program) (x : Row) (n : Nat) := age P (tape x n) x (edge n)
def screen (P : CTS.Program) (x : Row) (n : Nat) := movie x (signalTimes P x n)

def showAfter (P : CTS.Program) (x : Row) (t : Nat) :=
  ∃n,Stop x n ∧ ∃s,t≤s ∧ Strike.alarm.fires (screen P x n s)

theorem sense (P : CTS.Program) (u : Word) (k : Nat) :
    crosses k (Z P u k) ↔ (line P u k).length≤10 := by
  have a := TrackNeedle.full (6*k) (line P u k)
  unfold crosses Z ratio rank
  constructor
  · intro y
    by_cases n : (line P u k).length≤10
    · exact n
    have b : 2^(33+6*k)≤2^(limit (6*k) (line P u k)) :=
      Nat.pow_le_pow_right (by decide) (by unfold Queue.limit;omega)
    rw [Nat.pow_add] at b;omega
  intro l
  rw [←Nat.pow_add]
  exact Nat.le_trans a.2 (Nat.pow_le_pow_right (by decide) (by unfold Queue.limit;omega))

variable {P : CTS.Program} {u : Word} {x : Row} (q : Ongoing P u) (r : Loaded x u)

include q r in
theorem issuedAt : signalTimes P x u.length=Z P u := by
  rw [signalTimes,r.2.2.1,ages q r.1 r.2.1]

include q r in
theorem physical (t : Nat) :
    Strike.alarm.fires (screen P x u.length t) ↔
      ∃i,(line P u (i/3)).length≤10 ∧ t=sorted (Z P u) (i+1)+978 := by
  rw [screen,issuedAt q r,allTicks (regular P u) r.1]
  simp only [sense]

include q r in
theorem negative (w : ∀k,10<(line P u k).length) (t : Nat) : ¬showAfter P x t := by
  rintro ⟨n,d,s,_,a⟩
  rw [d.unique r.2.2.2] at a
  obtain ⟨i,g,_⟩ := (physical q r s).mp a
  exact Nat.not_lt.mpr g (w _)

include q r in
theorem positiveAfter (t : Nat) {k : Nat} (a : t≤k)
    (f : (line P u k).length≤10) : showAfter P x t := by
  have h := Strike.floorDate (schedule (regular P u)) (3*k+1)
  unfold Strike.date at h
  refine ⟨_,r.2.2.2,sorted (Z P u) (3*k+1)+978,by omega,(physical q r _).mpr ?_⟩
  exact ⟨3*k,by rw [show 3*k/3=k by omega];exact f,rfl⟩

end Rule30.TrackAria
