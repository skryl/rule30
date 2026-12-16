import Rule30.CopperGuardSuffixStrobe

/-!
Even a gate required to distinguish genuine from counterfeit launches
only when the stroboscopic empty test is positive would give such a test.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open TrackSignal.Span (stride clock Walk Report Action)
open Queue.Binary (age)
open DoubleRelay.Bobbin

variable (g : Gate m) (P w : Word)

def Visit (t : Nat) :=
  ∃ j, Walk P ((span P).code.row w) j (frame ((span P).code.row w) t)

def Authenticates := ∀ t, stride P ∣ t →
    Action P (frame ((span P).code.row w) t) none →
    (grants g (span P) w t=true ↔ Visit P w t)

theorem exactGate (h : ∀ t, grants g (span P) w t=true ↔ Visit P w t) :
    Authenticates g P w := fun t _ _ => h t

theorem permission (h : Authenticates g P w) :
    alarm (monitor g (probe P)) (span P) w ↔ Report P ((span P).code.row w) := by
  rw [detection]
  constructor
  · rintro ⟨t,a,b⟩
    obtain ⟨e,u⟩ := (fired _ _ _).mp b
    obtain ⟨j,d⟩ := (h t e u).mp a
    exact ⟨j,_,d,u⟩
  rintro ⟨j,y,d,u⟩
  obtain ⟨k,rfl⟩ := scheduled P d
  have l := Nat.dvd_mul_right (stride P) k
  exact ⟨_,(h _ l u).mpr ⟨j,d⟩,(fired P w _).mpr ⟨l,u⟩⟩

def Authorizes (tape : Input) :=
  ∀ {n : Nat} (p : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n)),
    Authenticates g P (tape p z)

theorem fixedGate (h : Authorizes g Track.Fixed.P (@Track.Fixed.input)) :
    Decides (monitor g (probe Track.Fixed.P)) (span Track.Fixed.P) (@Track.Fixed.input) :=
  fixedSpan _ (fun p z => permission _ _ _ (h p z))

theorem twinGate (h : Authorizes g Track.Twin.Fixed.P (@Track.Twin.Fixed.seed)) :
    Decides (monitor g (probe Track.Twin.Fixed.P)) (span Track.Twin.Fixed.P) (@Track.Twin.Fixed.seed) :=
  twinSpan _ (fun p z => permission _ _ _ (h p z))

end Rule30.Copper.GuardSuffix
