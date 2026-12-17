import Rule30.TrackPairReadSnapshotTheorem
import Rule30.CookScene
import Rule30.CompassQueueTrial

/-! Two readings of one unmodified orbit and the obstruction to a
freely translated halt signal. The location-aware reading uses the
absolute right edge. Width alone is used on a different, padded seed. -/
namespace Rule30.TrackPairRead.Snapshot.Orbit
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin.Track
open Pulse (Word)
open Cook.Scene
set_option Elab.async false
set_option maxHeartbeats 2200000

def input (p : Two.CM.Table) (s : Two.CM.State) :=
  Fixed.input (Two.CM.program p) (Two.CM.start p s)

def seed (p : Two.CM.Table) (s : Two.CM.State) :=
  Fixed.encoding.row (input p s)

/-- The moving history-dependent observation and the stateless observation
of the present row, with its absolute right endpoint, recognize the same
source halts on exactly the same physical seeds. -/
theorem both (p : Two.CM.Table) (s : Two.CM.State) (cut : Nat) :
    (Fixed.report (seed p s) ↔ Two.CM.Terminates p s) ∧
    ((∃t, cut<t ∧ onRow .calibrated Fixed.source small (run (seed p s) t)) ↔
      Two.CM.Terminates p s) :=
  ⟨(Fixed.moving (Two.CM.program p) (Two.CM.start p s)).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s)), fixedEdge _ p s slower cut⟩

/-- The collision need not have any a priori bound on its duration.
It can always be reproduced, with all its relative positions unchanged,
on any other instance, even arbitrarily late. -/
theorem movie (p q : Two.CM.Table) (s u : Two.CM.State) (t : Nat)
    (i : Int) (height cut : Nat) :
    ∃n ≥ cut, clip (seed p s) t i height = clip (seed q u) (t+n) (i+↑n) height :=
  replay (Cook.Scene.queue Fixed.source (input p s) (input q u)) t i height cut

/-- Even a single fixed CM2 table with different initial counters
already contradicts a location-independent finite-clip halt test. -/
theorem noScene (test : (h : Nat) → (Fin h → Nat → Bool) → Prop) :
    ¬(∀ (p : Two.CM.Table) (s : Two.CM.State),
       sees test (seed p s) ↔ Two.CM.Terminates p s) := by
  intro h
  have y := (h Two.CM.example3 ⟨0,1,0⟩).mpr ((Two.CM.example3_result 1 0).mpr (by decide))
  have z := (sameQueue test Fixed.source (input Two.CM.example3 ⟨0,1,0⟩)
    (input Two.CM.example3 ⟨0,0,0⟩)).mp y
  have d := (Two.CM.example3_result 0 0).mp ((h Two.CM.example3 ⟨0,0,0⟩).mp z)
  exact (Nat.lt_irrefl 0) d

/-- For the width encoding a clip completely east of both markers in
moving coordinates is still a clip of the common orbit. -/
theorem east (p : CTS.Program) (w : Word) (t : Nat) (i : Int) (h : Nat)
    (far : Width.west p w < i-↑t-↑h) :
    clip (Width.padded p w) t i h = clip ((Queue.code p).row w) t i h := by
  funext d k
  have l := d.isLt
  have a := Width.protectedSuffix p w (t+d.val) (i+↑k-↑(t+d.val:Nat)) (by omega)
  rwa [Ruler.frame, Ruler.frame, Int.sub_add_cancel] at a

theorem eastReplay (p : CTS.Program) (u v : Word) (t : Nat)
    (i : Int) (h cut : Nat) (a : Width.west p u < i-↑t-↑h)
    (b : Width.west p v < i-↑t-↑h) :
    ∃ n ≥ cut, clip (Width.padded p u) t i h =
      clip (Width.padded p v) (t+n) (i+↑n) h := by
  obtain ⟨n,l,f⟩ := replay (Cook.Scene.queue p u v) t i h cut
  refine ⟨n,l,?_⟩
  rw [east p u t i h a, east p v (t+n) (i+↑n) h (by omega), f]

end Rule30.TrackPairRead.Snapshot.Orbit
