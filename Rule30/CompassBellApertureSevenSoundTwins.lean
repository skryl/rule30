import Rule30.CompassBellApertureSevenSoundPairs
import Rule30.CompassBellCrestFocusSeries

/-! Both single-site readings on the same Grid trajectories.
Each original command occupies exactly thirteen physical steps. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Two
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Bell.Crest.Scan.Split.Grid.Series (Bank)

variable (a : Bank)

theorem gridBoth :
    let x := Compare.Series.code.row a.seed
    if a.hit then Both x (13*a.testAt+110) else steady x := by
  have h := Compare.Series.exact a
  have p := Series.start (Compare.Series.init a)
  dsimp only
  by_cases e : a.hit
  · rw [if_pos e] at h ⊢
    have g := Compare.Series.packet e
    rw [Compare.Series.sample,Compare.Series.scene,←run_add] at g
    rw [show 13*a.testAt+110=13*a.testAt+11+99 by omega]
    apply both p h (by omega)
    change Pulse (run (Compare.Series.code.row a.seed) (13*a.testAt+11)) 0
    rw [Compare.Series.installed];exact g
  rw [if_neg e] at h ⊢
  exact silent p h

theorem gridEcho :
    let x := Compare.Series.code.row a.seed
    if a.hit then Echo.triple.fires (run x (13*a.testAt+24)) ∧
      ∀i<13*a.testAt+24,¬Echo.triple.fires (run x i) else ¬Echo.triple.eventually x := by
  have e := Series.exact a
  have h := Series.start (Compare.Series.init a)
  dsimp only
  split at e
  · rename_i g
    rw [if_pos g,show 13*a.testAt+24=13*a.testAt+12+12 by omega]
    exact Echo.along h e (by omega)
  rename_i g
  rw [if_neg g]
  exact Echo.absent (Echo.continued h e)

theorem gridVerdict :
    let x := Compare.Series.code.row a.seed
    let mark := Bell.Crest.Scan.Split.Grid.accepts a.seed
    (Two.alarm.eventually x ↔ mark) ∧ (hears x ↔ mark) ∧
    (inlet.eventually x ↔ mark) ∧ (Echo.hears x ↔ mark) ∧
    (Echo.triple.eventually x ↔ mark) := by
  have e := gridBoth a
  have v := gridEcho a
  have k := sound a
  dsimp only at e v ⊢
  rw [a.verdict] at k ⊢
  by_cases p : a.hit
  · rw [if_pos p] at e v
    exact ⟨iff_of_true ⟨_,e.now⟩ p,iff_of_true e.error.first.1 p,
      iff_of_true ⟨_,(e.error.request e.ready).2.1⟩ p,k,iff_of_true ⟨_,v.1⟩ p⟩
  rw [if_neg p] at e v
  have g := e.safe (initial (Series.start (Compare.Series.init a)))
  exact ⟨iff_of_false g.2.2 p,iff_of_false g.1 p,iff_of_false g.2.1 p,k,iff_of_false v p⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Two
