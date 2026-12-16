import Rule30.TrackStationResult

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)

/-- Two auxiliary microticks per generation. Position d in the
auxiliary lattice is d cells west of the moving eastern tip. -/
def stamp (a d : Nat) := 2*a+d

theorem raw (B : Board) (a d : Nat) :
    bit B a d=run B.x (stamp a d/2) (B.origin+↑(stamp a d/2)-↑d) := by
  rw [TrackStation.bit,TrackRay.sample]
  unfold TrackRay.point stamp
  rw [show (2*a+d)/2=a+d/2 by omega]
  congr 1;omega

theorem outward (a d z : Nat) (l : d≤z) : stamp a d+(z-d)=stamp a z := by
  unfold stamp;omega

theorem before {a b d z : Nat} (l : a<b) (g : d≤z) :
    stamp a d+(z-d)<stamp b z := by
  rw [outward _ _ _ g];unfold stamp;omega

theorem next (a d : Nat) :
    stamp (a+1) d=stamp a d+2 ∧ stamp a (d+1)=stamp a d+1 := by
  unfold stamp;omega

variable {B : Board} {a d : Nat}

/-- Each incoming sweep may advance by one cell only. The latch
at that cell updates before the next sweep can reach the cell. -/
theorem link (B : Board) (a d : Nat) :
    Pass B 0 a ∧
    (Pass B (d+1) a ↔ Pass B d a ∧ bit B a d=true) ∧
    (EndAt B a d ↔ Pass B d a ∧ bit B a d=false) ∧
    (Known B (a+1) d ↔ Known B a d ∨ EndAt B a d) := by
  refine ⟨fun _ h => by omega,TrackStation.passing ..,?_,TrackStation.localLatch ..⟩
  constructor
  · intro l
    exact ⟨l.admit.mpr (Nat.le_refl _),l.2.1⟩
  exact fun h => ⟨Nat.zero_le _,h.2,fun _ _ e g => Bool.noConfusion ((h.1 _ e).symm.trans g)⟩

end Rule30.TrackMesh
