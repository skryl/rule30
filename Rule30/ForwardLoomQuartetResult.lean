import Rule30.ForwardLoomQuartetRestart
import Rule30.ForwardLoomSpoolSimulation

/-! No timekeeping or earlier sample is needed. The same four
stationary cells detect empty tape even after late connection. -/
namespace Rule30.ForwardLoom.Quartet
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open Quick.Seven.Library.Steer.Back (repair restore)
open Spark.Source (stops)
open Spark.Gate (patched)

theorem window {x : Row} {t a : Nat} (h : Cadence.Window x t a) (s : Nat) :
    detects x s ↔ run x t (Key.tap a)=true :=
  (restart h.armed s).trans h.signal

theorem spark (n : Nat) {j : Nat} (a : j≤n+1) (s : Nat) :
    let w := Spark.Source.input n j
    detects (Spark.Source.code.row w) s ↔ stops w :=
  (restart (Spark.Source.opening n _ (Spark.Source.width n a)).armed s).trans
    ((Spark.Source.ringsAt n a).trans (Spark.Source.classification n a).symm)

theorem suppress {x y : Row} {t a : Nat} (h : Cadence.Window x t a)
    (b : ∀i<Key.tap a,y i=run x t i) (d : ∀i>Key.tap a,y i=run x t i)
    (l : y (Key.tap a)=false) (u : Nat) :
    ¬alarm (patched x y t u) := by
  unfold patched
  split
  · intro f
    have e := (window h 0).mp ⟨u,Nat.zero_le _,f⟩
    exact (first h.armed (h.high e)).2.2 _ (by unfold Cadence.miss;omega) f
  let z := repair x t (Key.tap a) y
  have p : run z t=y := (restore d).1
  have c : Cadence.Window z t a := ⟨by rw [p];exact Key.preserved h.openAt b,h.far,h.phase⟩
  rw [←p,←run_add,Nat.add_sub_of_le (by omega)]
  intro f
  have e := (window c 0).mp ⟨u,Nat.zero_le _,f⟩
  rw [p,l] at e
  contradiction

variable {n b c z : Nat} {w : Word}

theorem spool (h : Spool.Valid n b z w) (a : Fold.legal n b c) (s : Nat) :
    let v := Spool.input n b c z w
    detects (Spool.code.row v) s ↔ stops v :=
  (window (h.past (h.bound a)).window s).trans
    ((Spool.contact h (h.bound a)).trans (Spool.classification h a).symm)

theorem date (h : Spool.Valid n b z w) (a : Fold.legal n b c) (u : Nat) :
    let v := Spool.input n b c z w
    initial (Spool.code.row v) u ↔ u=Spool.report n v+5 ∧ stops v := by
  intro v
  rw [timing (h.past (h.bound a)).window.armed,Spool.classification h a]
  constructor
  · rintro ⟨d,e,rfl⟩
    have y := (Spool.word h (h.bound a) d).mp e
    rw [y.1]
    exact ⟨rfl,y.2⟩
  rintro ⟨rfl,l⟩
  exact ⟨_,(Spool.word h (h.bound a) _).mpr ⟨rfl,l⟩,rfl⟩

theorem veto (h : Spool.Valid n b z w) (l : c≤n) (a : b≤c) (u : Nat) :
    let v := Spool.input n b c z w
    ¬alarm (patched (Spool.code.row v) (Spool.edit n v) (Spool.ticks n v) u) := by
  intro v
  apply suppress (h.past l).window
  · intro i d
    apply Classical.byContradiction
    intro e
    exact Int.ne_of_lt d ((Spool.single n v i).mp e)
  · intro i d
    apply Classical.byContradiction
    intro e
    exact Int.ne_of_gt d ((Spool.single n v i).mp e)
  exact Bool.eq_false_iff.mpr (fun f =>
    ((Spool.single n v _).mpr rfl) (f.trans ((Spool.contact h l).mpr a).symm))

end Rule30.ForwardLoom.Quartet
