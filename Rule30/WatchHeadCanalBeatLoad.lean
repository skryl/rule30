import Rule30.WatchHeadCanalBeatSeries

/-! Read the literal tag tape by the existing fixed block parser.
Each request has its own position. No minimum is computed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Bell.Crest.Scan.Split.Grid.Series (Bank synchronized increasing separated)
open Compare.Series (second sites ready model)
open Compare (Clear)
open Compare.Series (readSites readFirst)
def code := encode (fun w => cutoff (readFirst w)) (fun w => (readSites w).map ask)

theorem installed (a : Bank) : code.row a.seed=layout a := by
  have z : readSites a.seed=sites a := by
    rw [readSites,a.readHeight,←a.stageCount]
    exact Bell.Crest.Scan.Split.Grid.Series.parse a.uniformStages
  have h : readFirst a.seed=Compare.Series.first a := by
    rw [readFirst,a.readHeight,a.readBound];rfl
  have g : cutoff (readFirst a.seed)%36=21 := by rw [h];exact aligned a
  rw [code,mounted _ _ _ g]
  rw [h,z];rfl

def scene (a : Bank) (j : Nat) := run (layout a) j

theorem mountedAt (a : Bank) (j : Nat) : run (code.row a.seed) j=scene a j := by
  rw [installed];rfl

variable {a : Bank} {j : Nat}

theorem prior (e : Compare.Series.ready a j) : Clear (layout a) j := by
  intro t l
  by_cases p : a.hit
  · have h : j≤a.testAt := Nat.le_of_not_gt (fun u => e _ u (a.first p).2)
    exact (yes p).2 _ (by omega)
  exact fun f => quiet p ⟨_,f⟩


theorem immediate (e : Compare.Series.ready a j) :
    Watched.alarm.fires (scene a j) ↔ model.marked (a.atStep j) := by
  constructor
  · intro f
    have p := (verdict a).mp ⟨j,f⟩
    have h : j≤a.testAt := Nat.le_of_not_gt (fun u => e _ u (a.first p).2)
    rcases Nat.lt_or_eq_of_le h with l|l
    · exact False.elim ((yes p).2 _ l f)
    rw [l];exact (a.first p).2
  intro m
  have p : a.hit := Classical.byContradiction (fun q => a.quiet q _ m)
  have h : j≤a.testAt := Nat.le_of_not_gt (fun u => e _ u (a.first p).2)
  have k : a.testAt≤j := Nat.le_of_not_gt (fun u => a.live _ u m)
  rw [Nat.le_antisymm h k]
  exact (yes p).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
