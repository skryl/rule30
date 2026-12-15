import Rule30.CompassBellApertureSevenSoundWave
import Rule30.CompassBellCrestGridSeriesTests

/-! A literal oscillator pulse for every live binary tag command.
The marked command itself breaks the oscillator at offset twelve.
The timing includes every intervening ordinary Rule 30 tick. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Series
open Rotor.Front.Pair.Compass
open Bell.Crest.Scan.Split.Grid.Series (Bank)
open Queue.Tower (trial)
open Queue.Tower.Sentry.Canal

variable {x : Row} {s r : CTS.Config Compare.Series.model.prog} {a : Bank} {j : Nat}

theorem start (e : Compare.Series.sim.Rel s x) : Lower x 0 0 := by
  obtain ⟨a,j,p,_,rfl⟩ := e
  exact (Compare.Series.persists a (t:=13*j)
    (fun _ l => Compare.Series.prior p _ (by omega))).phase (by omega)

theorem stable (e : Compare.Series.sim.Rel s x) {t : Nat} (l : t≤11) :
    Lower (run x t) 0 t := by
  have q : Quiet x t := fun i g => Compare.Series.allEarlier e i (by omega)
  exact q.lower (start e)

theorem onBeat (e : Compare.Series.sim.Rel s x) {t : Nat} (l : t≤11) :
    face (run x t)=beat t ∧ ¬alarmBit.fires (run x t) :=
  ⟨normal (stable e l),silent (stable e l)⟩

theorem finalPhase (e : Compare.Series.sim.Rel s x) :
    (Compare.Series.model.marked s → face (run x 12)=(false,false,true,false)) ∧
    (¬Compare.Series.model.marked s → face (run x 12)=beat 12) := by
  have q := stable e (t:=11) (by decide)
  refine ⟨fun p => disturbed q ((Compare.Series.atEleven e).mpr p) rfl,?_⟩
  exact fun p => normal (q.next (fun h => p ((Compare.Series.atEleven e).mp
    ((atZero _).mpr h))))

theorem reports (e : Compare.Series.sim.Rel s x) :
    alarmBit.fires (run x 12) ↔ Compare.Series.model.marked s := by
  rw [alarmBit_iff]
  exact ⟨fun h => Classical.byContradiction (fun p =>
    ordinary 12 (((finalPhase e).2 p).symm.trans h)),(finalPhase e).1⟩

theorem command (e : Compare.Series.sim.Rel s x) {t : Nat} (l : t<13) :
    (Ticks (run x t) ↔ t=0) ∧ (alarmBit.fires (run x t) ↔ t=12 ∧ Compare.Series.model.marked s) := by
  by_cases h : t≤11
  · have q := onBeat e h
    rw [tick q.1,Nat.mod_eq_of_lt l]
    exact ⟨Iff.rfl,iff_of_false q.2 (by omega)⟩
  rw [show t=12 by omega,reports e,and_iff_right rfl]
  refine ⟨iff_of_false ?_ (by decide),Iff.rfl⟩
  unfold Ticks
  by_cases p : Compare.Series.model.marked s
  · rw [(finalPhase e).1 p];decide
  rw [(finalPhase e).2 p];decide

def sim : Simulation (@CTS.next Compare.Series.model.prog) Compare.Series.model.marked alarmBit where
  Rel := Compare.Series.sim.Rel
  finish := by
    intro s x e m
    exact ⟨12,(reports e).mpr m⟩
  advance := by
    intro s x e m
    refine ⟨13,by decide,?_,fun i l f => m (((command e l).2.mp f).2)⟩
    obtain ⟨a,j,p,rfl,rfl⟩ := e
    exact ⟨a,j+1,Compare.Series.onwards p m,(Bell.Crest.Scan.Split.Grid.advance _ _).symm,
      Compare.Series.moves a _⟩

theorem initialized (a : Bank) :
    sim.Rel (Bell.Crest.Scan.Split.Grid.initial a.seed) (Compare.Series.code.row a.seed) :=
  Compare.Series.init a

theorem unique (p : sim.Rel s x) (q : sim.Rel r x) : s=r :=
  Compare.Series.functional p q

theorem everyTick (a : Bank) :
    alarmBit.eventually (Compare.Series.code.row a.seed) ↔ Bell.Crest.Scan.Split.Grid.accepts a.seed :=
  (sim.correct (initialized a)).symm

theorem nonregular : ¬Ring.Peak.Color.regular (fun w => alarmBit.eventually (Compare.Series.code.row w)) :=
  Bell.Crest.Scan.Split.Grid.Series.nonregular 0 (fun a _ => everyTick a)

theorem exact (a : Bank) :
    if a.hit then Break (Compare.Series.code.row a.seed) (13*a.testAt+12)
    else Rings (Compare.Series.code.row a.seed) := by
  have h := Compare.Series.exact a
  have p := start (Compare.Series.init a)
  have g := a.candidate.1
  have f := a.phaseAt a.live
  rw [g] at f
  change 15=a.testAt%36 at f
  by_cases u : a.hit
  · rw [if_pos u] at h ⊢
    exact failure p h (by omega) (by omega)
  rw [if_neg u] at h ⊢
  exact quiet p h

theorem heard (a : Bank) :
    Failed (Compare.Series.code.row a.seed) ↔ Bell.Crest.Scan.Split.Grid.accepts a.seed := by
  rw [a.verdict]
  have h := exact a
  split at h
  · exact iff_of_true h.failed (by assumption)
  exact iff_of_false h.safe.2 (by assumption)

end Rule30.Watched.Control.Seven.Edge.Sound.Series
