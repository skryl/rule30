import Rule30.TrackLyricLane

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

def after (L : Lane) (p : Nat × Nat) : Nat × Nat :=
  if p.2+1<length (L p.1) then (p.1,p.2+1) else (p.1+1,0)

def atPoint (L : Lane) (p : Nat × Nat) := stamp p.1 (L p.1) p.2

theorem interval {a b q d j : Nat} {x : Option Nat} (ab : a<b) (bq : b<q) (qd : q<d)
    (r : a%7=6) (s : b%7=5) (t : q%7=1) (u : d%7=6)
    (v : ∀c,x=some c → a<c ∧ c<q ∧ c%7=3) (h : j<length x) :
    let z := stampAt a b q x j
    let w := if j+1<length x then stampAt a b q x (j+1) else d
    z<w ∧ (good (w-z) ↔ (∃c,x=some c ∧ c<b) ∧ j<2) := by
  cases x with
  | none =>
    change j<3 at h
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      simp [length,stampAt,good] <;> omega
  | some c =>
    obtain ⟨av,vq,vc⟩ := v c rfl
    change j<4 at h
    have e : c<b ∨ b<c := by omega
    rcases e with l|l
    · rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
        simp [length,stampAt,good,l,Nat.min_eq_right (Nat.le_of_lt l),
          Nat.max_eq_left (Nat.le_of_lt l)] <;> omega
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp [length,stampAt,good,Nat.min_eq_left (Nat.le_of_lt l),
        Nat.max_eq_right (Nat.le_of_lt l)] <;> omega

theorem transition {L : Lane} (v : Proper L) (p : Nat × Nat)
    (h : p.2<length (L p.1)) :
    atPoint L p<atPoint L (after L p) ∧
      (good (atPoint L (after L p)-atPoint L p) ↔ Early L p.1 ∧ p.2<2) := by
  have z : atPoint L (after L p)=(if p.2+1<length (L p.1) then
      stamp p.1 (L p.1) (p.2+1) else start (p.1+1)) := by
    unfold after atPoint
    split
    · rfl
    simp [stamp,stampAt]
  rw [z]
  obtain ⟨a,b,c⟩ := separated p.1
  obtain ⟨r,s,t⟩ := residues p.1
  exact interval a b c r s t (residues (p.1+1)).1 (fun i e =>
    ⟨(v _ i e).1,(v _ i e).2.1,(v _ i e).2.2.2⟩) h

end Rule30.TrackLyric
