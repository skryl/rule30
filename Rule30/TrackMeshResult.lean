import Rule30.TrackMeshInhibit

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)
open TrackStation (Aligned State start)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

def input := place (Twin.Fixed.seed p s)

/-- The stop is on the auxiliary channel at lab site zero.
No physical Rule 30 cell is asserted to carry this event. -/
theorem fixed :
    (∃T,Stop (input p s) Twin.Fixed.program T) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (halt (nonempty p s) _).trans (Twin.Fixed.correct p s)

theorem quiet (g : ¬Halts (Two.step p) (Two.stopped p) s) (T : Nat) :
    ¬Stop (input p s) Twin.Fixed.program T :=
  fun e => g ((fixed p s).mp ⟨T,e⟩)

theorem reports (g : Halts (Two.step p) (Two.stopped p) s) :
    ∃T,∀t,Stop (input p s) Twin.Fixed.program t ↔ t=T := by
  obtain ⟨n,v⟩ := (fixed p s).mpr g
  exact ⟨n,fun t => ⟨fun w => sole (nonempty p s) w v,by rintro rfl;exact v⟩⟩

end Rule30.TrackMesh
