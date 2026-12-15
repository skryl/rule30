import Rule30.CompassBellCrestTempoFieldCarryCarolMove

/-! After the delayed launch, changing either one at the returned front also preserves the original phase forever. So does changing the original writer. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Watched.Control.Seven.Edge.Sound (face beat)
open Canal.Chime (splice pairCap)

def reverse (x : Row) (j k : Nat) (i : Int) :=
  flip (run x (time j+k)) (place j+i)
def change (x : Row) (j k : Nat) (i : Int) :=
  splice x (time j+k) (reverse x j k i)

variable {j : Nat} {x : Row}

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option Elab.async false

theorem Band.writer (a : Band x j true) (t : Nat) :
    face (change x j 0 33 t)=beat t := by
  have q := Beacon.reversed a.hot (Canal.site (distance j)+33)
  rw [(Canal.Chime.initial (distance j)).2.2,Canal.Chime.board,position] at q
  apply a.steady (by decide : 0≤182)
  · exact (q.trim (by omega)).copy (Canal.lower _ _ _)
  exact Beacon.hold (t:=0) (u:=130) (z:=Canal.Chime.seed false)
    (by decide +kernel) (q.trim (by omega))

theorem Band.offspring (a : Band x j true) (i : Int) (l : i=212 ∨ i=210) (t : Nat) :
    face (change x j 182 i t)=beat t := by
  have q := Beacon.reversed (a.hot.move 182) (place j+i)
  rw [(Canal.Chime.pairField _).2,position,←run_add] at q
  apply a.steady (by decide : 182≤182)
  · apply (q.trim (by omega)).copy
    intro k
    rw [Tower.Sentry.flip,Tower.trial,if_neg (by omega),Canal.lower]
  rcases l with rfl|rfl
  · rw [show place j+212=place j+1+↑(211:Nat) by omega,Canal.complement] at q
    exact Beacon.hold (t:=182) (u:=1027-182) (z:=pairCap ^^^ 2^211)
      (by decide +kernel) (q.trim (by omega))
  rw [show place j+210=place j+1+↑(209:Nat) by omega,Canal.complement] at q
  exact Beacon.hold (t:=182) (u:=806-182) (z:=pairCap ^^^ 2^209)
    (by decide +kernel) (q.trim (by omega))

end Rule30.ForwardLoom.Carol
