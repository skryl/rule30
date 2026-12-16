import Rule30.TrackToggleRay

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

variable {u : Word} (h : u≠[]) {P : CTS.Program} {T s : Nat}

include h in
theorem detector (P : CTS.Program) :
    (∃T,Stop u P T) ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  rw [←TrackStack.detector h P]
  constructor
  · rintro ⟨_,v⟩
    obtain ⟨_,f,_⟩ := (delayOne h P).mp v
    exact ⟨_,f⟩
  rintro ⟨t,v⟩
  exact ⟨t+1,(delayOne h P).mpr ⟨t,v,rfl⟩⟩

include h in
theorem sole (x : Stop u P T) (y : Stop u P s) : T=s := by
  obtain ⟨n,f,rfl⟩ := (delayOne h P).mp x
  obtain ⟨m,g,rfl⟩ := (delayOne h P).mp y
  rw [TrackStack.sole h f g]

variable {m : Nat} (p : Program (Fin m)) (c : Two.Config (Fin m))

theorem fixed :
    (∃T,Stop (Twin.Fixed.seed p c) Twin.Fixed.program T) ↔
      Halts (Two.step p) (Two.stopped p) c :=
  (detector (nonempty p c) _).trans (Twin.Fixed.correct p c)

theorem quiet (g : ¬Halts (Two.step p) (Two.stopped p) c) (T : Nat) :
    ¬Stop (Twin.Fixed.seed p c) Twin.Fixed.program T :=
  fun e => g ((fixed p c).mp ⟨T,e⟩)

theorem reports (g : Halts (Two.step p) (Two.stopped p) c) :
    ∃T,∀t,Stop (Twin.Fixed.seed p c) Twin.Fixed.program t ↔ t=T := by
  obtain ⟨n,v⟩ := (fixed p c).mpr g
  exact ⟨n,fun t => ⟨fun w => sole (nonempty p c) w v,by rintro rfl;exact v⟩⟩

end Rule30.TrackToggle
