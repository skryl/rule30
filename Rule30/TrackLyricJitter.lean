import Rule30.TrackLyricAge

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

def Drop (P : CTS.Program) (u : Word) (η : Lane) :=
  ∀k d,η k=some d → d≤span (slot P u k) ∧ 7*blockTime∣d

def full : Lane := fun _ => some 0

theorem complete (P : CTS.Program) (u : Word) : Drop P u full := by
  intro k d a
  simp [full] at a
  rw [←a];exact ⟨Nat.zero_le _,Nat.dvd_zero _⟩

variable {P : CTS.Program} {u : Word} {η : Lane} {k d : Nat}
    (q : Ongoing P u) (w : Drop P u η)

include q w in
theorem timed (v : η k=some d) :
    Allowed (slot P u k) (optional (Z P u k)+d) := by
  obtain ⟨a,b⟩ := w k d v
  obtain ⟨f,g⟩ := variableSlot (Z P u k)
  have l := lower q k
  have h := upper q k
  have e := broad (slot P u k)
  refine ⟨?_,?_,Nat.dvd_add f (Nat.dvd_trans (Nat.dvd_mul_left _ 7) b),?_⟩
  · unfold start optional
    unfold blockTime at *;omega
  · unfold finish optional
    unfold blockTime at *;omega
  have h7 : 7∣d := Nat.dvd_trans (Nat.dvd_mul_right _ _) b
  rw [Nat.add_mod,g,Nat.mod_eq_zero_of_dvd h7]

include w in
theorem short (v : η k=some d) :
    optional (Z P u k)+d<gate (slot P u k) ↔ (line P u k).length≤10 := by
  have z := (w k d v).1
  have b := broad (slot P u k)
  constructor
  · intro f
    by_cases e : (line P u k).length≤10
    · exact e
    have a : 2^33≤2^(3*(line P u k).length) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have y := TrackNeedle.weight (line P u k)
    have m : span (slot P u k)*(2^32+1)≤beginAt (Z P u k) := by
      rw [beginAt,Z,Queue.formula,span,period,rank,Nat.mul_assoc S]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    simp only [gate,optional,ratio] at f
    unfold blockTime at *;omega
  intro h
  have m : beginAt (Z P u k)≤span (slot P u k)*2^30 := by
    rw [beginAt,Z,Queue.formula,span,period,rank,Nat.mul_assoc S]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans (Queue.bounded _)
      (Nat.pow_le_pow_right (by decide) (by omega))))
  unfold gate optional ratio
  unfold blockTime at *;omega

/-- Required raw contact for a bridge consuming x168 429 ticks before
    the base date. The bridge itself is a separate obligation. -/
def request (z d : Nat) := optional z+d-429

theorem setup (z d : Nat) :
    beginAt z+3*blockTime<request z d ∧ request z d+429=optional z+d ∧
      request z d+448=optional z+d+19 := by
  unfold request optional blockTime;omega

end Rule30.TrackLyric
