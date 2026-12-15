import Rule30.CompassBellCrestGridSeriesCause

/-!
All source tapes of a given height have equal length. Changing
only the threshold preserves every mask position and moves the
single threshold defect. The signal criterion is an existential
statement over the individual stage comparisons.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
open Pulse (Word)

theorem Bank.seedSize (a : Bank) : a.seed.length=2^a.h*43*unit a.h a.h 0 := by
  rw [Bank.seed,size a.uniformStages,a.stageCount]

theorem projections (h n m i : Nat) (w : Word) :
    (series h n i w).map (fun a => port h a.m)=
      (series h m i w).map (fun a => port h a.m) := by
  induction w generalizing i with
  | nil => rfl
  | cons x w ih => rw [series,series,List.map_cons,List.map_cons,ih];rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank projections)

theorem independently {a b : Bank} (h : a.h=b.h) (m : a.mask=b.mask) : sites a=sites b := by
  rw [sites,sites,Bank.stages,Bank.stages,h,m]
  exact projections _ _ _ _ _

theorem relocate {a b : Bank} (h : a.h=b.h) (m : a.mask=b.mask) :
    layout b=flip (flip (layout a) (firstPort .gt (first a))) (firstPort .gt (first b)) := by
  funext i
  by_cases q : i=firstPort .gt (first b)
  · subst i
    by_cases v : first b=first a
    · simp [flip,trial,v,threshold]
    simp [flip,trial,threshold,v,show firstPort .gt (first b)≠firstPort .gt (first a)
      by unfold firstPort origin;omega]
  rw [flip,trial,if_neg q]
  by_cases p : i=firstPort .gt (first a)
  · subst i
    have e : first a≠first b := fun v => q (by rw [v])
    simp [flip,trial,threshold,e]
  rw [flip,trial,if_neg p]
  simp only [layout,ridge,p,q,independently h m]

theorem criterion (a : Bank) :
    Watched.alarm.eventually (code.row a.seed) ↔ ∃ k,k<a.n ∧ a.mask[k]?=some true :=
  (everyTick a).trans a.acceptsAny

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
