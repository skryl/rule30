import Rule30.CompassBellCrestTempoFieldCarryCarolLatch

/-! The cone of an earlier intervention leaves every later raw job unchanged through the moment that the two returned ones arrive. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Canal.Chime (splice)

def fixed (x : Row) (j : Nat) (y : Nat → Row) :=
  ∀ u≤182,∀ i : Int,place j<i → y (time j+u) i=run x (time j+u) i
def changed (x : Row) (t : Nat) (i : Int) :=
  splice x t (flip (run x t) i)

variable {x : Row} {j k t : Nat} {i : Int}

theorem earlierFixed (h : i+↑(time j)+182<place j) : fixed x j (changed x t i) := by
  intro u l s r
  rw [changed,splice]
  split
  · rfl
  conv =>
    rhs
    rw [show time j+u=t+(time j+u-t) by omega,run_add]
  apply light_cone
  intro d lo hi
  rw [Tower.Sentry.flip,Tower.trial,if_neg (by omega)]

theorem separated (e : k<j) : place k+57+↑(time j)+182<place j := by
  unfold place time epoch
  have g := Beacon.monotone (show slot k+1≤slot j by unfold slot;omega)
  have h := (Beacon.distance (slot k)).2
  have d := (Beacon.distance (slot j)).1
  omega

theorem missFixed (e : k<j) : fixed x j (change x k 0 57) :=
  earlierFixed (t:=time k) (separated e)

theorem small (j : Nat) : 533+↑(time j)+182<place j := by
  unfold place time epoch
  have a := Beacon.room (slot j)
  unfold epoch at a
  have b := (Beacon.distance (slot j)).1
  omega

theorem stationFixed (l : i≤533) : fixed x j (changed x t i) :=
  earlierFixed (by have := small j;omega)

end Rule30.ForwardLoom.Carol
