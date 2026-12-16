import Rule30.TrackCableHits

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)

variable {L : Line} {u : Word} {j a t s k : Nat}

theorem residue (n : Nat) : n%8<8 ∧ (n+1)%8=(n%8+1)%8 ∧
    (n%8=0 ↔ ∃k,n=8*k) := by
  refine ⟨by omega,by omega,?_⟩
  exact (Nat.dvd_iff_mod_eq_zero).symm

theorem Regular.later (g : Regular L u j a) (e : a≤s) : Regular L u j s :=
  fun _ v => g _ (Nat.le_trans e v)

/-- One more stationary divider cell grants the exact next cadence.
There is no need to know the current divisor in the cell. -/
theorem Regular.divided (g : Regular L u j a) (l : a≤s) (e : 2^(j+3)∣epoch u+s) :
    Regular (divide L s) u (j+3) s := by
  have h : 2^j∣epoch u+s :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right j 3)) e
  have z (k : Nat) : Count L s (8*k) (s+2^(j+3)*k) := by
    rw [Nat.pow_add,show (2:Nat)^3=8 by decide,Nat.mul_assoc]
    exact g.nth l h _
  intro t p
  constructor
  · rintro ⟨i,y⟩
    rw [y.unique (z i),←Nat.add_assoc]
    exact Nat.dvd_add e (Nat.dvd_mul_right ..)
  intro f
  have d : 2^(j+3)∣t-s := by
    rw [show t-s=(epoch u+t)-(epoch u+s) by omega]
    exact Nat.dvd_sub f e
  obtain ⟨i,o⟩ := d
  exact ⟨i,by rw [show t=s+2^(j+3)*i by omega];exact z i⟩

end Rule30.TrackCable
