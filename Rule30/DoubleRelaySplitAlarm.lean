import Rule30.DoubleRelaySplitPhase

/-!
A stationary, first-occurrence strict comparison. When X is smaller,
the one that ends the X gap runs all the way to the rightmost site
of the detector, with four zeros in front of it.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
variable {x : Row} {r y : Nat}

theorem Ready.strict (h : Ready x r y) (lt : r<y) :
    First x (512*r+7) := (h.phase 0 (by omega)).strict lt (by omega)

theorem Ready.iff (h : Ready x r y) : alarm.eventually x ↔ r<y :=
  (h.phase 0 (by omega)).iff (by omega) (by omega)

theorem compare (r y : Nat) : alarm.eventually (seed r y) ↔ r<y :=
  (setup r y).iff

theorem timing (r y : Nat) (lt : r<y) : First (seed r y) (512*r+7) :=
  (setup r y).strict lt

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
