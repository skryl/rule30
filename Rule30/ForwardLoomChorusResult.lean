import Rule30.ForwardLoomChorusFirst
import Rule30.ForwardLoomPocketWatch
import Rule30.ForwardLoomSpoolSimulation

/-! The same passive conjunction reports two different kinds of
events on their respective installations. -/
namespace Rule30.ForwardLoom.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue
open Spark.Source (stops)

theorem between {x : Row} {n : Nat} (h : Armed x (site n)) (s : Nat) :
    listening x s ↔ Column.detects x :=
  (restart h s).trans (Column.equivalence h).symm

theorem panel (w : Word) (s : Nat) :
    listening (Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel.code.row w) s ↔
      Halts CTS.next Relay.target.marked (CTS.initial Relay.program w) :=
  (between (Column.armed w) s).trans (Column.panel w)

theorem pocket (a b : Bool) (s : Nat) :
    listening (Spark.Pocket.board a b) s ↔ Spark.Pocket.stops a b :=
  (between (Spark.Pocket.armed a b) s).trans (Spark.Pocket.alarm a b)

theorem date (a b : Bool) (t : Nat) :
    earliestReport (Spark.Pocket.board a b) t ↔ Spark.Pocket.stops a b ∧ t=Spark.Pocket.date a :=
  (firstFive (Spark.Pocket.armed a b)).trans (Spark.Pocket.breakAt a b t)

theorem spark (n : Nat) {j : Nat} (a : j≤n+1) (s : Nat) :
    let w := Spark.Source.input n j
    listening (Spark.Source.code.row w) s ↔ stops w :=
  (restart (Spark.Source.opening n _ (Spark.Source.width n a)).armed s).trans
    ((Spark.Source.ringsAt n a).trans (Spark.Source.classification n a).symm)

variable {n b c z : Nat} {w : Word}
theorem spool (h : Spool.Valid n b z w) (a : Fold.legal n b c) (s : Nat) :
    let v := Spool.input n b c z w
    listening (Spool.code.row v) s ↔ stops v :=
  (restart (h.past (h.bound a)).window.armed s).trans
    ((Spool.ringsAt h (h.bound a)).trans (Spool.classification h a).symm)

theorem time (h : Spool.Valid n b z w) (a : Fold.legal n b c) (u : Nat) :
    let v := Spool.input n b c z w
    earliestReport (Spool.code.row v) u ↔ u=Spool.report n v ∧ stops v := by
  dsimp only
  rw [firstFive (h.past (h.bound a)).window.armed,
    Spool.classification h a]
  exact Spool.beat h (h.bound a) u

end Rule30.ForwardLoom.Chorus
