import Rule30.TrackLyricLoss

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
open TrackDuet (Book boot issue Matches Tail)
open ForwardLoom.Spur (heads)

def Listen (s : Nat) := ∃r,start r<s ∧ s<gate r

theorem unique {r j t : Nat} (a : start r<t) (b : t<finish r)
    (c : start j<t) (d : t<finish j) : r=j := by
  rcases Nat.lt_trichotomy r j with l|l|l
  · have h := increasing (show r+1≤j from l)
    unfold finish at b
    unfold start at c;omega
  · exact l
  have h := increasing (show j+1≤r from l)
  unfold finish at d
  unfold start at a;omega

theorem window {L : Lane} (v : Proper L) {r c : Nat} (g : L r=some c) :
    Listen c ↔ c<gate r := by
  obtain ⟨a,b,_⟩ := v r c g
  constructor
  · rintro ⟨j,d,e⟩
    have l := unique a b d (Nat.lt_trans e (separated j).2.1)
    rwa [l]
  exact fun y => ⟨r,a,y⟩

variable {P : CTS.Program} {u : Word} {η : Lane} {k d : Nat}
    (q : Ongoing P u) (w : Drop P u η)

include q w in
theorem permitted (a : η k=some d) :
    Listen (optional (Z P u k)+d) ↔ (line P u k).length≤10 := by
  have e : route P u η (slot P u k)=some (optional (Z P u k)+d) :=
    (inserted _).mpr ⟨k,d,rfl,a,rfl⟩
  exact (window (proper q w) e).trans (short w a)

/-- Converts every proposed optional or mandatory event to the
    prospective East pickup time. This is a timing interface only. -/
theorem bridge {L : Lane} (v : Proper L) {r s : Nat} (a : Event L r s) :
    ∃i,s=i*524288 ∧
      s+69537=i*524288+69108+429 ∧
      s+69537+19=i*524288+69556 ∧
      s+69537+978=i*524288+70515 := by
  obtain ⟨i,e⟩ := (inside v a).2.2
  unfold blockTime at e
  exact ⟨i,by omega,by omega,by omega,by omega⟩

include q w in
theorem external (a : η k=some d) :
    ∃i,optional (Z P u k)+d=i*524288 ∧
      beginAt (Z P u k)+3*blockTime+69537<i*524288+69108 ∧
      i*524288+69108+448=i*524288+69556 ∧
      (Listen (i*524288) ↔ (line P u k).length≤10) := by
  have e : route P u η (slot P u k)=some (optional (Z P u k)+d) :=
    (inserted _).mpr ⟨k,d,rfl,a,rfl⟩
  obtain ⟨i,y,_⟩ := bridge (proper q w) (.inr (.inr (.inr e)))
  have v := setup (Z P u k) d
  exact ⟨i,y,by omega,by omega,by rw [←y];exact permitted q w a⟩

end Rule30.TrackLyric
