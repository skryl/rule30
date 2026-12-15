import Rule30.CompassBellApertureSevenSoundFeed

/-! A common receiver for all launch ranks on one reference
clock. The loaded table and selected tap stay in the live run. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Shell

open Rotor.Front.Pair.Compass.Queue
open Flare

structure Choice where
  ref : Fast.Clock
  order : Nat
  power : ref.P=2^order
  k : Nat

namespace Choice
variable (c : Choice)

def mount (e u : Nat) : Feed where
  t := c.ref.P*u
  ref := c.ref
  k := c.k
  entry := e
  order := c.order
  power := c.power


theorem aim {e u : Nat} {a : Bool} (value : c.ref.row (e+u) (c.ref.tap c.k)=a) :
    At (c.mount e u).physical (c.ref.P*u) 0 a := (c.mount e u).sense rfl value

theorem loaded {p : CTS.Program} (h : c.ref.Loaded p) (e u : Nat) :
    (c.mount e u).clock.Loaded p :=
  (c.mount e u).loaded h

theorem common (e f u : Nat) (i : Int) (h : i<(c.mount e u).mouth) :
    run (c.mount e u).physical (c.ref.P*u) i=run (c.mount f u).physical (c.ref.P*u) i := by
  let b := (c.mount e u).endAt
  change i<b+33 at h
  have l := (c.mount e u).waiting
  have r := (c.mount f u).waiting
  change run (c.mount e u).physical (c.mount e u).t i=
      run (c.mount f u).physical (c.mount f u).t i
  by_cases g : i≤b
  · rw [show i=b-↑(b-i).toNat by omega]
    exact (l.1 _).trans (r.1 _).symm
  rw [show i=b+1+↑(i-b-1).toNat by omega]
  exact (l.2 _ (by omega)).symm.trans (r.2 _ (by omega))

end Choice
end Rule30.Watched.Control.Seven.Edge.Sound.Shell
