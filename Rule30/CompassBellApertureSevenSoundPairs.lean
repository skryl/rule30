import Rule30.CompassBellApertureSevenSoundSurge
import Rule30.CompassBellApertureSevenSoundDoublet
import Rule30.CompassBellApertureSevenSoundSeries

/-! Two additional oscillator readings on unchanged guard layouts.
The first applies even to the original command-per-pulse Grid rows.
The second has simultaneous spatial and temporal 00. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Two
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry
open Canal (Lower)

theorem guard (n m : Nat) (b : Bool) :
    if b=true ∧ m≤n then Both (masked n m b) (arrival m+99)
    else steady (masked n m b) := by
  split
  · rename_i r
    rw [r.1,openGate r.2]
    have z := (Canal.each (13*m) (13*m)).2
    rw [show Canal.site (13*m)-41*↑(13*m:Nat)=0 by unfold Canal.site;omega,
      show 1142+129*(13*m)=arrival m by unfold arrival;omega] at z
    exact both (Sound.lower m true) (Sound.first m) (by unfold arrival;omega) z
  rename_i r
  exact silent (mounted n m b) (mt (marked n m b).mp r)

theorem grid (a : Bell.Crest.Scan.Split.Grid.Series.Bank) :
    let x := Canal.Compare.Series.code.row a.seed
    if a.hit then Echo.Error x (13*a.testAt+25) else Echo.steady x := by
  have e := Series.exact a
  have h := Series.start (Canal.Compare.Series.init a)
  dsimp only
  split at e
  · rename_i g
    rw [if_pos g,show 13*a.testAt+25=13*a.testAt+12+13 by omega]
    exact Echo.carry h e (by omega)
  rename_i g
  rw [if_neg g]
  exact Echo.continued h e

theorem sound (a : Bell.Crest.Scan.Split.Grid.Series.Bank) :
    Echo.hears (Canal.Compare.Series.code.row a.seed) ↔ Bell.Crest.Scan.Split.Grid.accepts a.seed := by
  rw [a.verdict]
  have e := grid a
  dsimp only at e
  split at e
  · exact iff_of_true e.first.1 (by assumption)
  exact iff_of_false (Echo.safe e) (by assumption)

end Rule30.Watched.Control.Seven.Edge.Sound.Two
