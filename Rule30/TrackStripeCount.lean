import Rule30.TrackStripeLatch

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackSeed (levelAt boundAge)
variable {u : Word} (h : u≠[])

open Classical in
noncomputable def phase (u : Word) (t : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => if Known u t d then (phase u t d+1)%3 else phase u t d

variable {t d e : Nat}

theorem small (u : Word) (t d : Nat) : phase u t d<3 := by
  induction d with
  | zero => rw [phase];omega
  | succ d ih => rw [phase];split <;> omega

theorem skip (w : d≤e) (z : ∀i,d≤i → i<e → ¬Known u t i) :
    phase u t e=phase u t d := by
  induction e with
  | zero => rw [show d=0 by omega]
  | succ e ih =>
    by_cases l : d=e+1
    · rw [l]
    rw [phase,if_neg (z _ (by omega) (by omega))]
    exact ih (by omega) (fun i a x => z i a (by omega))

include h in
theorem count (j : Nat) (l : 2^j≤t) : phase u t (depth u j)=j%3 := by
  induction j with
  | zero =>
    rw [skip (d:=0) (Nat.zero_le _) ?_,phase]
    intro d _ b g
    obtain ⟨i,_,rfl⟩ := (learned h).mp g
    cases i with
    | zero => omega
    | succ i => have := growing u (show 0<i+1 by omega);omega
  | succ j ih =>
    have v := Nat.two_pow_pos j
    have z : 2^j<t := by rw [Nat.pow_succ] at l;omega
    have y : Known u t (depth u j) := (learned h).mpr ⟨j,z,rfl⟩
    rw [skip (d:=depth u j+1) (growing u (show j<j+1 by omega)) ?_,
      phase,if_pos y,ih (by omega)]
    · omega
    intro d a b g
    obtain ⟨i,_,rfl⟩ := (learned h).mp g
    rcases Nat.lt_trichotomy i j with p|p|p
    · have := growing u p;omega
    · subst i;omega
    rcases Nat.lt_or_eq_of_le (show j+1≤i by omega) with x|x
    · have := growing u x;omega
    subst i;omega

end Rule30.TrackStripe
