import Rule30.CompassBellCrestGridPaceHead

/-!
A single-valued simulation on raw binary tapes. Initialization
is phase zero and advances have the same duration throughout.
The reporter is the ordinary two-cell stationary detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Pace
open Bell.Crest.Scan.Split.Grid.Pace (Job)

variable {a : Job} {j : Nat} {s r : CTS.Config model.prog} {x : Row}

theorem onwards (e : ready a j) (m : ¬model.marked (a.atStep j)) : ready a (j+1) := by
  intro i l
  by_cases g : i=j
  · rw [g];exact m
  exact e _ (by omega)

theorem moves (a : Job) (j : Nat) : run (scene a j) 13=scene a (j+1) := by
  rw [scene,scene,←run_add,Nat.mul_succ]

theorem clear (e : ready a j) (m : ¬model.marked (a.atStep j)) :
    Clear (scene a j) 13 := by
  intro t l
  rw [scene,←run_add]
  exact prior (onwards e m) _ (by omega)

def sim : Simulation (@CTS.next model.prog) model.marked Watched.alarm where
  Rel s x := ∃ (a : Job) (j : Nat),ready a j ∧ s=a.atStep j ∧ x=scene a j
  finish := by
    rintro _ _ ⟨a,j,e,rfl,rfl⟩ m
    exact ⟨11,(immediate e).mpr m⟩
  advance := by
    rintro _ _ ⟨a,j,e,rfl,rfl⟩ m
    exact ⟨13,by decide,⟨a,j+1,onwards e m,(Bell.Crest.Scan.Split.Grid.advance _ _).symm,moves a _⟩,clear e m⟩

theorem init (a : Job) : sim.Rel (Bell.Crest.Scan.Split.Grid.initial a.seed) (code.row a.seed) :=
  ⟨a,0,fun _ l => by omega,rfl,position a⟩

theorem functional (h : sim.Rel s x) (g : sim.Rel r x) : s=r := by
  rcases h with ⟨a,i,p,rfl,rfl⟩
  rcases g with ⟨b,j,q,rfl,e⟩
  obtain ⟨rfl,rfl⟩ := identifies p q e
  rfl

theorem atTen (e : sim.Rel s x) (q : s.phase=model.mark) :
    s.tape.head?=some (run x 10 2) := by
  rcases e with ⟨a,i,p,rfl,rfl⟩
  exact carries p q

theorem atEleven (e : sim.Rel s x) : Watched.alarm.fires (run x 11) ↔ model.marked s := by
  rcases e with ⟨a,i,p,rfl,rfl⟩
  exact immediate p

theorem allEarlier (e : sim.Rel s x) : Clear x 11 := by
  rcases e with ⟨a,i,p,rfl,rfl⟩
  intro t l
  rw [scene,←run_add]
  exact prior p _ (by omega)

theorem everyTick (a : Job) : Watched.alarm.eventually (code.row a.seed) ↔ Bell.Crest.Scan.Split.Grid.accepts a.seed :=
  (sim.correct (init a)).symm

theorem exact (a : Job) :
    if a.hit then Watched.Control.First (code.row a.seed) (13*a.testAt+11)
      else ¬Watched.alarm.eventually (code.row a.seed) := by
  rw [position]
  split
  · next p => exact yes p
  next p => exact fun e => p ((verdict a).mp e)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Pace
