import Rule30.TrackSeedScope

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

/-- The filtered and unfiltered channels cross the same n cells.
The first accepted packet starts an ordinary Cable receiver at -n.
Its reply crosses those n cells once more to fixed site zero. -/
def Stop (u : Word) (P : CTS.Program) (T : Nat) :=
  ∃p a d,Channel u p ∧ FirstAge u a ∧
    TrackCable.Output (date u a+u.length) (fun t => p (a+t)) P d ∧ T=d+u.length

variable {u : Word} (h : u≠[]) {P : CTS.Program}

include h in
theorem detector (P : CTS.Program) :
    (∃n,Stop u P n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  constructor
  · rintro ⟨n,p,a,d,c,f,w,z⟩
    rw [(activated ..).mp f] at w
    rw [view h c] at w
    exact TrackCable.verify h (TrackCable.init h P) w
  intro z
  obtain ⟨p,c⟩ := existsChannel u
  obtain ⟨d,w⟩ := TrackCable.arrive (start:=date u (epoch u)+u.length) h (TrackCable.init h P) z
  exact ⟨_,p,epoch u,d,c,(activated ..).mpr rfl,by rw [view h c];exact w,rfl⟩

include h in
theorem sole {n s : Nat} (v : Stop u P n) (w : Stop u P s) : n=s := by
  obtain ⟨p,a,d,c,f,e,rfl⟩ := v
  obtain ⟨q,b,k,g,j,l,rfl⟩ := w
  rw [(activated ..).mp f] at e
  rw [(activated ..).mp j] at l
  rw [view h c] at e
  rw [view h g] at l
  rw [TrackCable.unique e l]

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

theorem fixed :
    (∃T,Stop (Twin.Fixed.seed p s) Twin.Fixed.program T) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (detector (nonempty p s) _).trans (Twin.Fixed.correct p s)

theorem quiet (g : ¬Halts (Two.step p) (Two.stopped p) s) (T : Nat) :
    ¬Stop (Twin.Fixed.seed p s) Twin.Fixed.program T :=
  fun e => g ((fixed p s).mp ⟨T,e⟩)

theorem reports (g : Halts (Two.step p) (Two.stopped p) s) :
    ∃T,∀t,Stop (Twin.Fixed.seed p s) Twin.Fixed.program t ↔ t=T := by
  obtain ⟨n,v⟩ := (fixed p s).mpr g
  exact ⟨n,fun t => ⟨fun w => sole (nonempty p s) w v,by rintro rfl;exact v⟩⟩

end Rule30.TrackSeed
