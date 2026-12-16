import Rule30.TrackDuetResult
import Rule30.ForwardLoomB75StrikeAlarm
import Rule30.DoubleRelayBobbinTrackLatchOrderBand

namespace Rule30.TrackAria
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000

/-- Physical dates are multiples of one Strike return period. -/
abbrev S : Nat := 7*2^40*blockTime
abbrev ratio : Nat := 2^32
def rank (k : Nat) := 2^(6*k)
def period (k : Nat) := S*rank k
def beginAt (z : Nat) := S*z
def reset (z : Nat) := beginAt z+10*blockTime
def flight (k z : Nat) := beginAt z+(7*ratio*rank k+6)*blockTime
def drift (z : Nat) := beginAt z+(7*z+4)*blockTime
def crosses (k z : Nat) := z≤ratio*rank k

/-- Unordered inputs. No comparison between the two delays. -/
def Edge (k z t : Nat) :=
  t=reset z ∨ t=flight k z ∨ t=drift z

/-- Chronological order for analysis only. -/
def stamp (k z i : Nat) :=
  if i=0 then reset z else
  if i=1 then min (flight k z) (drift z) else max (flight k z) (drift z)

theorem earlier (k z : Nat) : drift z<flight k z ↔ crosses k z := by
  unfold drift flight crosses ratio blockTime
  omega

theorem later (k z : Nat) : flight k z<drift z ↔ ¬crosses k z := by
  unfold drift flight crosses ratio blockTime
  omega

theorem positive (k : Nat) : 0<rank k := Nat.two_pow_pos _

theorem bounds {k z : Nat} (l : rank k≤z) {t : Nat} (a : Edge k z t) :
    beginAt z+3*blockTime<t ∧ 64*(t+19)<65*beginAt z := by
  have y := positive k
  rcases a with rfl|rfl|rfl <;>
    simp only [reset,flight,drift,beginAt,S,ratio,blockTime] <;> omega

theorem first (k z : Nat) : stamp k z 0=reset z := rfl

theorem eitherDate (k z i : Nat) : Edge k z (stamp k z i) := by
  unfold stamp Edge
  split
  · exact .inl rfl
  split
  · rcases Nat.le_total (flight k z) (drift z) with a|a
    · exact .inr (.inl (Nat.min_eq_left a))
    exact .inr (.inr (Nat.min_eq_right a))
  rcases Nat.le_total (flight k z) (drift z) with a|a
  · exact .inr (.inr (Nat.max_eq_right a))
  exact .inr (.inl (Nat.max_eq_left a))

theorem second (k z : Nat) : stamp k z 1=min (flight k z) (drift z) := by
  simp [stamp]

theorem third (k z : Nat) : stamp k z 2=max (flight k z) (drift z) := by
  simp [stamp]

theorem covers (k z t : Nat) :
    Edge k z t ↔ ∃i,i<3 ∧ stamp k z i=t := by
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,by decide,first _ _⟩
    · rcases Nat.le_total (flight k z) (drift z) with a|a
      · exact ⟨1,by decide,(second _ _).trans (Nat.min_eq_left a)⟩
      exact ⟨2,by decide,(third _ _).trans (Nat.max_eq_left a)⟩
    rcases Nat.le_total (flight k z) (drift z) with a|a
    · exact ⟨2,by decide,(third _ _).trans (Nat.max_eq_right a)⟩
    exact ⟨1,by decide,(second _ _).trans (Nat.min_eq_right a)⟩
  rintro ⟨i,_,rfl⟩
  exact eitherDate _ _ _

end Rule30.TrackAria
