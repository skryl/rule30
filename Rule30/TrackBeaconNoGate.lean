import Rule30.TrackBeaconRestart
import Rule30.TrackBeaconTwo

/-! On both the standard fixed Queue and the fixed Beacon interpreter,
no location-free finite movie, or unanchored test on fixed moving rays,
can recognize two-counter halting. The five opportunities still have
the exact halting meaning when visits begin at the installed origin. -/
namespace Rule30.TrackBeacon
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Ruler (frame)
set_option Elab.async false

abbrev One := Fin 1 → Two.Instr (Fin 1)
def halt : One := fun _ => .halt
def loop : One := fun _ => .incX 0

theorem stopsNow (s : Two.Config (Fin 1)) :
    Halts (Two.step halt) (Two.stopped halt) s := ⟨0,rfl⟩

theorem never (s : Two.Config (Fin 1)) : ¬Halts (Two.step loop) (Two.stopped loop) s := by
  rintro ⟨_,h⟩
  cases h

variable {A : Row → Prop}

theorem Invariant.fail (a : Invariant A) (s : Two.Config (Fin 1)) (seed : One → Row)
    (e : Echo (seed loop) (seed halt)) :
    ¬∀p,A (seed p) ↔ Halts (Two.step p) (Two.stopped p) s :=
  fun h => never s ((h loop).mp (a e ((h halt).mpr (stopsNow s))))

theorem Invariant.beacon (a : Invariant A) (s : Two.Config (Fin 1)) :
    ¬∀p : One,A (install p s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  a.fail s (fun p => install p s) (sameOrbit clock _ _)

theorem Invariant.twin (a : Invariant A) (s : Two.Config (Fin 1)) :
    ¬∀p : One,A (Twin.Fixed.row p s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  a.fail s (fun p => Twin.Fixed.row p s) (original Twin.Fixed.program _ _)

theorem Invariant.standard (a : Invariant A) (s : Two.Config (Fin 1)) :
    ¬∀p : One,A (Fixed.encoding.row (Fixed.input p s)) ↔ Halts (Two.step p) (Two.stopped p) s :=
  a.fail s (fun p => Fixed.encoding.row (Fixed.input p s)) (original Fixed.source _ _)

theorem falseTrains (s : Two.Config (Fin 1)) :
    (∀i,i≤4 → ¬Report clock (install loop s) i) ∧
    (∃K,Train clock (install halt s) K ∧
      ∀T,∃D,T<D ∧ Train clock (frame (install loop s) D) K) := by
  refine ⟨fun i hi z => never s ((fixed loop s hi).mp z),?_⟩
  obtain ⟨K,h⟩ := (fixedBurst halt s).mpr (stopsNow s)
  exact ⟨K,h,restart (sameOrbit clock _ _) h⟩

theorem fixedCopies {m n : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))
    (r : Fin n → Two.Instr (Fin n)) (u : Two.Config (Fin n)) (K T : Nat)
    (g : Train clock (install r u) K) :
    ∃D,T<D ∧ Train clock (frame (install p s) D) K :=
  restart (sameOrbit clock _ _) g T

end Rule30.TrackBeacon
