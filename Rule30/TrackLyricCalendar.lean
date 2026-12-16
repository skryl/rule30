import Rule30.TrackAriaResult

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

/-- The same three background dates for all tables and inputs. -/
def index (r : Nat) := r*r*r+8*r
def span (r : Nat) := period (index r)
def start (r : Nat) := 4*span r+3*blockTime
def gate (r : Nat) := ratio*span r+6*blockTime
def finish (r : Nat) := span (r+1)-3*blockTime
def optional (z : Nat) := beginAt z+5*blockTime

theorem indexLarge (r : Nat) : r≤index r := by unfold index;omega

theorem expands (r : Nat) : 6*index r+3*(r*r+r)+48≤6*index (r+1) := by
  simp only [index,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc];omega

theorem scaleUp (r : Nat) :
    span r*2^(3*(r*r+r))*2^48≤span (r+1) := by
  rw [span,span,period,period,rank,rank,Nat.mul_assoc S,Nat.mul_assoc S,
    ←Nat.pow_add,←Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (expands _))

theorem broad (r : Nat) : 8*blockTime≤span r := TrackAria.wide _

theorem grow (r : Nat) : 2^48*span r≤span (r+1) := by
  have a := Nat.le_mul_of_pos_right (span r) (Nat.two_pow_pos (3*(r*r+r)))
  rw [Nat.mul_comm];exact Nat.le_trans (Nat.mul_le_mul_right _ a) (scaleUp _)

theorem separated (r : Nat) :
    start r<gate r ∧ gate r<finish r ∧ finish r<start (r+1) := by
  have a := broad r
  have b := grow r
  unfold start gate finish ratio
  unfold blockTime at *;omega

theorem aligned (r : Nat) : blockTime∣start r ∧ blockTime∣gate r ∧ blockTime∣finish r := by
  have h : blockTime∣span r := TrackAria.multiple _
  exact ⟨Nat.dvd_add (Nat.dvd_trans h (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_left _ _),
    Nat.dvd_add (Nat.dvd_trans h (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_left _ _),
    Nat.dvd_sub (TrackAria.multiple _) (Nat.dvd_mul_left _ _)⟩

theorem multiple (r : Nat) : 7∣span r :=
  Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right 7 (2^40))
    (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)

theorem residues (r : Nat) :
    start r%7=6 ∧ gate r%7=5 ∧ finish r%7=1 := by
  obtain ⟨i,g⟩ := multiple r
  obtain ⟨j,y⟩ := multiple (r+1)
  have a := broad (r+1)
  unfold start gate finish ratio
  unfold blockTime at *;omega

theorem variableSlot (z : Nat) :
    blockTime∣optional z ∧ optional z%7=3 := by
  constructor
  · exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_mul_left _ (7*2^40))
      (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_left _ _)
  unfold optional beginAt S blockTime;omega

end Rule30.TrackLyric
