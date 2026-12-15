import Rule30.CompassBellApertureLock
import Rule30.CompassBellApertureGate
import Rule30.CompassBellApertureFlare
import Rule30.CompassBellApertureTimed

/-!
The recurring sensor, the one-launch sockets, and the generated-mark
family have different guarantees. A direct installation of Bell rays
10 and 11 over the three-tick wall already reports on an empty tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
open Rule30.Plan (Target)

def direct (x : Row) : Tape := fun i => x (10+↑i)

theorem false_empty (p : Target) (z j : Nat) :
    FirstLit (board 3 (direct (row p z j []))) 10 := by
  have raw : ∀ i : Fin 11, screen 0 (10+↑i.val)=(0xbb8f:Nat).testBit i := by
    decide +kernel
  have h : Matches (direct (row p z j [])) 11 0xbb8f := by
    intro i a
    have e := atRay (launch p z j []) (10+i) (by omega)
    rw [residue,List.head?_nil,label,show (↑(10+i:Nat):Int)=10+↑i by omega] at e
    exact e.trans (raw ⟨i,a⟩)
  have q : Begins 3 (direct (row p z j [])) 3 := by
    refine ⟨before h (by decide) (by decide +kernel),?_⟩
    rw [comparison h (by decide)]
    decide +kernel
  exact q.signal (by decide)

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
