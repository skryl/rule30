import Rule30.TrackCableSignal

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)
open TrackPointer (Meet Visit Repeat trips)

/-- The two consecutive depth tests in one raw tick are local.
A carried trit advances once per occupied site. At the first
low the two flags are fixed for the rest of the westward trip. -/
theorem together (B : Board) (t d : Nat) :
    (Pass B (d+2) t ↔ Pass B d t ∧ bit B t d=true ∧ bit B t (d+1)=true) ∧
    (EndAt B t d ↔ Pass B d t ∧ bit B t d=false) ∧
    (EndAt B t (d+1) ↔ Pass B d t ∧ bit B t d=true ∧ bit B t (d+1)=false) := by
  have z := (TrackMesh.link B t d).2.2.1
  have w := (TrackMesh.link B t (d+1)).2.2.1
  rw [TrackStation.passing] at w
  rw [TrackStation.passing,TrackStation.passing,and_assoc]
  rw [and_assoc] at w
  exact ⟨Iff.rfl,z,w⟩

theorem adjacent (u : Word) (a m : Nat) :
    bit (place u) a (2*m)=run (source u) (a+m) (east u a m) ∧
    bit (place u) a (2*m+1)=run (source u) (a+m) (east u a m-1) := by
  rw [sample,sample]
  rw [show 2*m/2=m by omega,show (2*m+1)/2=m by omega,
    show 2*m%2=0 by omega,show (2*m+1)%2=1 by omega]
  simp

theorem split (B : Board) (t d : Nat) :
    (Known B (t+1) d ↔ Known B t d ∨ EndAt B t d) ∧
    (Known B (t+1) (d+1) ↔ Known B t (d+1) ∨ EndAt B t (d+1)) :=
  ⟨TrackStation.localLatch ..,TrackStation.localLatch ..⟩

end Rule30.TrackCable
