import Rule30.CompassBellApertureSevenShoreRestart
import Rule30.CompassBellApertureSevenShoreSeparate
import Rule30.DrainUnique

/-!
Every-tick incidence between one marked binary cyclic tag system and
a fixed three-site Rule 30 detector. On prepared inputs the scanner
tracks the physical dynamics. This makes the direction of simulation
important. No embedding of arbitrary cyclic tag systems is asserted.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shore
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Tag (Bits)

abbrev goal := (Well.scanner machine).target

def empty (w : Bits) := Halts CTS.next CTS.halted (Drain.initial goal w)

theorem Ready.exhaustion {w : Bits} (u : Ready w) : empty w ↔ detects w :=
  (Drain.exhaustion goal w).symm.trans u.exact

theorem Ready.unique {w : Bits} (u : Ready w) :
    (∃ n,Drain.Final goal w n ∧ ∀ i,Drain.Final goal w i → i=n) ↔ detects w := by
  constructor
  · rintro ⟨n,p,_⟩
    apply u.exhaustion.mp
    refine ⟨n+1,?_⟩
    change (Drain.trace goal w (n+1)).tape=[]
    rw [Drain.after _ _ _ p _ (by omega)];rfl
  intro h
  obtain ⟨n,_,p⟩ := Drain.terminal goal w (u.exact.mpr h)
  exact ⟨n,p,fun i g => Drain.unique _ _ _ _ g p⟩

theorem ready {k n m : Nat} (p : extent n m≤2^k) : Ready (input k n m) :=
  ⟨_,_,_,_,fit n m,p,rfl⟩

theorem exhausted {k n m : Nat} (p : extent n m≤2^k) :
    empty (input k n m) ↔ m≤n :=
  (ready p).exhaustion.trans (physical _ _ _)

theorem emptyNonregular : ¬regular empty :=
  separate 0 (fun _ _ _ _ _ p => exhausted p)

end Rule30.Watched.Control.Seven.Edge.Shore
