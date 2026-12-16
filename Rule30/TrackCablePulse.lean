import Rule30.TrackCablePop

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)

def Arrival (p : Wire) (L : Line) (t : Nat) := L t ∧ (p t).fresh=true

variable {L : Line} {u : Word} (h : u≠[]) {j a r : Nat} {v : Word}

include h in
theorem pair (g : Regular L u j a) (z : epoch u+a=launch j v)
    (e : epoch u+r=2^(limit j v)) :
    First (Arrival (code u) L) a r ∧
    First (Arrival (code u) L) (r+1) (r+2^(limit j v)) := by
  have w := full j v
  rw [←z] at w
  have l := nextRecord h w.1 w.2 e
  have b := twice h e
  have q := l.1
  have x : 2^j∣2^(limit j v) := Nat.pow_dvd_pow _ (Nat.le_add_right _ _)
  have f : 2^j∣epoch u+r := by rw [e];exact x
  refine ⟨⟨q,⟨(g _ q).mpr f,(pulse h).mpr l.2.1⟩,?_⟩,
    b.1,⟨(g _ (by omega)).mpr ?_,(pulse h).mpr b.2.1⟩,?_⟩
  · intro t p y o;exact l.2.2 _ p y ((pulse h).mp o.2)
  · rw [←Nat.add_assoc];exact Nat.dvd_add f x
  intro t p y o;exact b.2.2 _ p y ((pulse h).mp o.2)

def atSite (start k t : Nat) := start+2*t+k

theorem travel (start k t : Nat) :
    atSite start (k+1) t=atSite start k t+1 := by
  unfold atSite;omega

end Rule30.TrackCable
