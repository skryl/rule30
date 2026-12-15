import Rule30.CompassGrowthCounterRaceGateSizes

/-!
The same observer can accept a single changed debit after
arbitrarily many preceding divisions. Its exact continuation
is the continuation of an independently encoded accepting
input, with an arbitrarily long second sequence of divisions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
open Stop (detector)
open Grid (firstX firstY spot)
open Rebound (digit scan)

def before (k d : Nat) := Grid.input (n k d) k (k+1)
def after (d : Nat) := Grid.input d d d
def turn (k d : Nat) := Grid.check (fromBoard k d) 0 (large k d) (small d)
def common (d : Nat) := Grid.check (toBoard d) 0 (small d) (small d)
def old (k d : Nat) := original (fromBoard k d) (large k d) (small d)
def new (k d : Nat) := replacement (fromBoard k d) (large k d) (small d)
def track (k d : Nat) := altered (fromBoard k d) (large k d) (small d)
def time (k d : Nat) := due (fromBoard k d) (large k d) (small d)
def watch (u : Pulse.Word) := Grid.watch (Grid.boot u) (Grid.code.row u)
def changed (k d : Nat) := Grid.watch (watch (before k d) (turn k d)) (new k d)
def station (d : Nat) := Grid.mark (.debit 0) (spot 0 (small d))

theorem originalRun (k d : Nat) :
    Grid.code.row (before k d)=(fromBoard k d).initial ∧
    Grid.boot (before k d)=Grid.mark .enter (Grid.east (firstX k)) ∧
    ¬Grid.detects (before k d) := by
  have g := Grid.transcript (n:=n k d) (i:=k) (j:=k+1)
    (by unfold n;omega) (by unfold n;omega)
  exact ⟨g.1,g.2.2,by rw [Grid.detects,before,g.1];exact March.never (lost k d)⟩

theorem acceptedRun (d : Nat) :
    Grid.code.row (after d)=(toBoard d).initial ∧
    Grid.boot (after d)=Grid.mark .enter (Grid.east (firstX d)) ∧
    Grid.detects (after d) := by
  have g := Grid.transcript (Nat.le_refl d) (Nat.le_refl d)
  exact ⟨g.1,g.2.2,(Grid.hit (Nat.le_refl d) (Nat.le_refl d)).mpr (Nat.le_refl _)⟩

theorem meet (k d : Nat) :
    watch (before k d) (turn k d)=station d ∧ watch (after d) (common d)=station d := by
  have p := aperture k d
  have a := ((origin k d).scans p.positive (Nat.le_of_lt p.earlier)).station
  have v := (target d).last.station
  simp only [Grid.debit,smallDigit] at a v
  rw [watch,watch,(originalRun k d).1,(originalRun k d).2.1,
    (acceptedRun d).1,(acceptedRun d).2.1]
  exact ⟨a,v⟩

theorem exchanged (k d : Nat) :
    Paired (toBoard d) (common d) (Grid.debit 0 (small d) (small d))
      (spot 0 (small d)) (new k d) :=
  (aperture k d).paired (target d).ready (good d)

theorem future (k d t : Nat) : changed k d t=watch (after d) (common d+t) := by
  have a := (exchanged k d).same t
  simp only [Grid.debit,smallDigit] at a
  have g := (meet k d).2
  unfold watch at g
  rw [changed,(meet k d).1,watch,Grid.plus,g,(acceptedRun d).1]
  exact a

structure Switch (k d : Nat) : Prop where
  silent : ¬Grid.detects (before k d)
  accepts : Grid.detects (after d)
  current : old k d=run (Grid.code.row (before k d)) (turn k d)
  commonStart : watch (before k d) (turn k d)=watch (after d) (common d)
  contact : Flip (old k d) (new k d) (small d)
  originalState : simulation.Rel (Grid.debit 0 (large k d) (small d)) (old k d)
  changedState : simulation.Rel (Grid.debit 0 (small d) (small d)) (new k d)
  legal : ∀t,changed k d t=watch (after d) (common d+t)
  earlier : ∀t<turn k d,track k d t=run (Grid.code.row (before k d)) t
  later : ∀t,track k d (turn k d+t)=run (new k d) t
  first : detector.fires (track k d (time k d))
  safe : ∀t<time k d,¬detector.fires (track k d t)

theorem cross (k d : Nat) : Switch k d := by
  have p := aperture k d
  have g := (origin k d).scans p.positive (Nat.le_of_lt p.earlier)
  obtain ⟨a,e⟩ := meet k d
  refine ⟨(originalRun k d).2.2,(acceptedRun d).2.2,?_,a.trans e.symm,p.flip,
    .inl ⟨_,g.current⟩,.inr ⟨_,_,_,exchanged k d⟩,future k d,?_,?_,p.first.1,p.first.2⟩
  · rw [(originalRun k d).1];rfl
  · intro t h
    unfold turn at h
    rw [(originalRun k d).1,track,altered,if_pos h];rfl
  intro t
  rw [turn,track,altered,if_neg (by omega),Nat.add_sub_cancel_left]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
