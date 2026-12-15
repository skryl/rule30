import Rule30.ForwardLoomEchoBeat
import Rule30.ForwardLoomEchoPeriod
import Rule30.ForwardLoomSpoolSimulation

/-! Actual empty tape at the Queue pin causes permanent loss of
every possible eventual period on one fixed pair of absolute cells. -/
namespace Rule30.ForwardLoom.Echo
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (stops)

theorem gate {x : Row} {t : Nat} (h : Spark.Gate x t) (s : Nat) :
    interrupted x 1 s ↔ run x t (Spark.probe t)=true :=
  (restart h.armed (by decide : (1:Int)+1<site 0) s).trans h.signal

theorem window {x : Row} {t a : Nat} (h : Cadence.Window x t a) (s : Nat) :
    interrupted x 1 s ↔ run x t (Key.tap a)=true :=
  (restart h.armed (by decide : (1:Int)+1<site 0) s).trans h.signal

theorem spark (n : Nat) {j : Nat} (a : j≤n+1) (s : Nat) :
    let w := Spark.Source.input n j
    interrupted (Spark.Source.code.row w) 1 s ↔ stops w :=
  (gate (Spark.Source.opening n _ (Spark.Source.width n a)) s).trans
    ((Spark.Source.pin n a).trans (Spark.Source.classification n a).symm)

variable {n b c z : Nat} {w : Word}

theorem spool (h : Spool.Valid n b z w) (a : Fold.legal n b c) (s : Nat) :
    let v := Spool.input n b c z w
    interrupted (Spool.code.row v) 1 s ↔ stops v :=
  (window (h.past (h.bound a)).window s).trans
    ((Spool.contact h (h.bound a)).trans (Spool.classification h a).symm)

theorem date (h : Spool.Valid n b z w) (a : Fold.legal n b c) (u : Nat) :
    let v := Spool.input n b c z w
    firstChange (Spool.code.row v) u ↔ u=Spool.report n v ∧ stops v := by
  dsimp only
  rw [synchronous (h.past (h.bound a)).window.armed,
    Spool.classification h a]
  exact Spool.beat h (h.bound a) u

theorem permanent (h : Spool.Valid n b z w) (a : Fold.legal n b c) :
    let v := Spool.input n b c z w
    ¬settlesPair (Spool.code.row v) 1 ↔ stops v :=
  (criterion (h.past (h.bound a)).window.armed (by decide : (1:Int)+1<site 0)).trans
    ((Spool.ringsAt h (h.bound a)).trans (Spool.classification h a).symm)

theorem recurrent (h : Spool.Valid n b z w) (a : Fold.legal n b c)
    (e : stops (Spool.input n b c z w)) (i : Int) :
    let v := Spool.input n b c z w
    ¬settles (Spool.code.row v) i ∨ ¬settles (Spool.code.row v) (i+1) :=
  single (h.past (h.bound a)).window.armed
    ((Spool.ringsAt h (h.bound a)).mpr ((Spool.classification h a).mp e)) i

end Rule30.ForwardLoom.Echo
