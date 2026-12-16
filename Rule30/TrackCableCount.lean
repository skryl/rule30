import Rule30.TrackMeshResult

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)

open Classical in
noncomputable def phase (B : Board) (t : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => if Known B t d then (phase B t d+1)%3 else phase B t d

variable {B : Board} {t d e : Nat}

theorem small (B : Board) (t d : Nat) : phase B t d<3 := by
  induction d with
  | zero => rw [phase];omega
  | succ d ih => rw [phase];split <;> omega

theorem skip (w : d≤e) (z : ∀i,d≤i → i<e → ¬Known B t i) :
    phase B t e=phase B t d := by
  induction e with
  | zero => rw [show d=0 by omega]
  | succ e ih =>
    by_cases l : d=e+1
    · rw [l]
    rw [phase,if_neg (z _ (by omega) (by omega))]
    exact ih (by omega) (fun i a x => z i a (by omega))

variable {u : Word} (h : u≠[])

include h in
theorem count (j : Nat) (l : 2^j≤epoch u+t) : phase (place u) t (depth j)=j%3 := by
  induction j with
  | zero =>
    rw [TrackRay.unit,phase,if_neg,phase]
    intro g
    obtain ⟨i,_,d⟩ := (TrackStation.learned h).mp g
    have := TrackRay.deep i;omega
  | succ j ih =>
    have v := Nat.two_pow_pos j
    have z : 2^j<epoch u+t := by rw [Nat.pow_succ] at l;omega
    have y : Known (place u) t (depth j) := (TrackStation.learned h).mpr ⟨j,z,rfl⟩
    rw [skip (d:=depth j+1) (TrackRay.growing (show j<j+1 by omega)) ?_,
      phase,if_pos y,ih (by omega)]
    · omega
    intro d a b g
    obtain ⟨i,_,rfl⟩ := (TrackStation.learned h).mp g
    rcases Nat.lt_trichotomy i j with p|p|p
    · have := TrackRay.growing p;omega
    · subst i;omega
    rcases Nat.lt_or_eq_of_le (show j+1≤i by omega) with x|x
    · have := TrackRay.growing x;omega
    subst i;omega

end Rule30.TrackCable
