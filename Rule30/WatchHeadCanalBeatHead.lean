import Rule30.WatchHeadCanalBeatLoad
import Rule30.CompassBellCrestGridSeriesTests

/-!
At every live visit to phase 15, site 1 is the read head.
A tick earlier, site 2 transmits the same bit while both
alarm sites are clear. A change at that site changes the alarm.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Bell.Crest.Scan.Split.Grid.Series (Bank synchronized increasing separated)
open Compare.Series (second sites ready model)
open Compare (Clear)

variable {a : Bank} {j : Nat}

theorem time (e : Compare.Series.ready a j) (q : (a.atStep j).phase=model.mark) :
    j%36=15 := by rw [←a.phaseAt e,q];rfl

theorem zero (e : Compare.Series.ready a j) (q : (a.atStep j).phase=model.mark) :
    scene a j 0=false :=
  clocked (loaded _ _) (prior e) (aligned a) (Or.inr (time e q))

theorem carries (e : Compare.Series.ready a j) (q : (a.atStep j).phase=model.mark) :
    (a.atStep j).tape.head?=some (scene a j 1) := by
  have z := immediate e
  rw [Canal.atZero,hit,zero e q,Int.zero_add,Plan.Target.marked] at z
  have l := a.active e
  cases t : (a.atStep j).tape with
  | nil => contradiction
  | cons v vs =>
    rw [t] at z
    cases v <;> cases r : scene a j 1 <;> simp [r,q] at z ⊢


theorem earlier (e : Compare.Series.ready a j) (q : (a.atStep j).phase=model.mark) :
    (a.atStep j).tape.head?=some (scene a (j-1) 2) := by
  rw [carries e q]
  exact congrArg some (transfer (loaded _ _) (prior e) (aligned a) (time e q))

theorem change (e : Compare.Series.ready a j) (q : (a.atStep j).phase=model.mark)
    (v : Bool) :
    Watched.alarm.fires (Rule30.step (trial (scene a (j-1)) 2 v)) ↔ v=true :=
  controls (loaded _ _) (prior e) (aligned a) (time e q) v


theorem probe {k : Nat} (e : Compare.Series.ready a (Compare.Series.visit a.h k)) :
    scene a (Compare.Series.visit a.h k-1) 2=decide (a.qualifies k) ∧
    (Watched.alarm.fires (scene a (Compare.Series.visit a.h k)) ↔ a.qualifies k) :=
  ⟨Option.some.inj ((earlier e (a.monitors e)).symm.trans (a.decision e)),
    (immediate e).trans (a.checked e)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
