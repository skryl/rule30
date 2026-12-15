import Rule30.WatchHeadCanalBeatHead

/-!
The phase-15 source and the stationary 01 detector agree from
initialization, with one Rule 30 tick per source transition.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Bell.Crest.Scan.Split.Grid.Series (Bank synchronized increasing separated)
open Compare.Series (second sites ready model)
open Compare (Clear)

variable {a : Bank} {j : Nat} {s : CTS.Config model.prog} {x : Row}

theorem advance (e : Compare.Series.ready a j) (m : ¬model.marked (a.atStep j)) :
    Clear (scene a j) 1 := by
  intro t l
  rw [scene,←run_add,show j+t=j by omega]
  exact fun f => m ((immediate e).mp f)

def sim : Simulation (@CTS.next model.prog) model.marked Watched.alarm where
  Rel s x := ∃ (a : Bank) (j : Nat),Compare.Series.ready a j ∧ s=a.atStep j ∧ x=scene a j
  finish := by
    rintro _ _ ⟨a,j,e,rfl,rfl⟩ m
    exact ⟨0,(immediate e).mpr m⟩
  advance := by
    rintro _ _ ⟨a,j,e,rfl,rfl⟩ m
    exact ⟨1,by decide,⟨a,j+1,Compare.Series.onwards e m,(Bell.Crest.Scan.Split.Grid.advance _ _).symm,
      by rw [scene,scene,←run_add]⟩,advance e m⟩

theorem init (a : Bank) : sim.Rel (Bell.Crest.Scan.Split.Grid.initial a.seed) (code.row a.seed) :=
  ⟨a,0,fun _ l => by omega,rfl,installed a⟩


theorem head (e : sim.Rel s x) (q : s.phase=model.mark) :
    s.tape.head?=some (x 1) := by
  rcases e with ⟨a,i,p,rfl,rfl⟩
  exact carries p q

theorem now (e : sim.Rel s x) : Watched.alarm.fires x ↔ model.marked s := by
  rcases e with ⟨a,i,p,rfl,rfl⟩
  exact immediate p

theorem everyTick (a : Bank) :
    Watched.alarm.eventually (code.row a.seed) ↔ Bell.Crest.Scan.Split.Grid.accepts a.seed :=
  (sim.correct (init a)).symm

theorem exact (a : Bank) :
    if a.hit then Watched.Control.First (code.row a.seed) a.testAt
      else ¬Watched.alarm.eventually (code.row a.seed) := by
  rw [installed]
  split
  · next p => exact yes p
  next p => exact quiet p

theorem nonregular :
    ¬Ring.Peak.Color.regular (fun w => Watched.alarm.eventually (code.row w)) :=
  Bell.Crest.Scan.Split.Grid.Series.nonregular 0 (fun a _ => everyTick a)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
