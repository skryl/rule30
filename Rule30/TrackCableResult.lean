import Rule30.TrackCableRead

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
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

def Reports (T : Nat) :=
  let u := Twin.Fixed.seed p s
  Output (tip0 u) (code u) Twin.Fixed.program T

/-- The two flags reach a stationary external receiver. The source
itself is a single warm pair with blank tails. -/
theorem fixed :
    (∃T,Reports p s T) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (detector (nonempty p s) _).trans (Twin.Fixed.correct p s)

theorem quiet (g : ¬Halts (Two.step p) (Two.stopped p) s) (T : Nat) :
    ¬Reports p s T := fun e => g ((fixed p s).mp ⟨T,e⟩)

theorem reports (g : Halts (Two.step p) (Two.stopped p) s) :
    ∃T,∀t,Reports p s t ↔ t=T := by
  obtain ⟨n,v⟩ := (fixed p s).mpr g
  exact ⟨n,fun t => ⟨fun w => unique w v,by rintro rfl;exact v⟩⟩

end Rule30.TrackCable
