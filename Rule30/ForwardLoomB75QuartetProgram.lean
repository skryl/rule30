import Rule30.ForwardLoomB75QuartetPin

namespace Rule30.ForwardLoom.B75.Quartet
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Meter (spins spinCost spinApply rotated)
open Strike (Cmd control controlSame Takes Region dock pin pack packSame execute extend elapsed)
open Home (loadSame batchSame)

abbrev Mode := Fin 4
def mode (t : Nat) : Mode :=
  if t%35=23 then 3 else if t%35=26 then 2 else if t%35=6 then 1 else 0
def next (v : Mode) (m : Label) (b : Bool) : Label :=
  if !b then m else if v=3 then (if m=1 ∨ m=3 then 2 else 0)
  else if v=2 then (if m=2 then 3 else 1)
  else if v=1 then 1 else 0
def report (v : Mode) (m : Label) (b : Bool) := v=3 ∧ m=3 ∧ b=true
def extra (v : Mode) : Code := if v=3 then [0] else []
def pre (v : Mode) := 6+cost (extra v)
def after (v : Mode) := 41-pre v
def launchTime (v : Mode) := 59+13*cost (extra v)
def payload (v : Mode) (y : Row) :=
  load (extra v) (control 36 (spins (after v)) y)
def first (v : Mode) (y : Row) := supply (payload v y)
def enter (v : Mode) (m : Label) (b : Bool) := apply (extra v) (image m b)
def startPhase (v : Mode) (m : Label) (b : Bool) :=
  rotated (after v) (arrive (enter v m b))

def rest (v : Mode) : List Cmd := [
  [(0,36),(1,36),(7,36),(2,36),(3,36),(6,36),(7,36),(6,36),(0,36),(6,36),(2,36),
   (3,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),
   (1,36),(1,36),(1,36),(1,36),(1,36),(0,36),(0,36),(7,45),(3,45),(5,45),(0,40)],
  [(7,36),(0,36),(4,36),(6,36),(0,36),(6,36),(1,36),(2,36),(7,36),(5,36),(1,36),
   (1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),
   (1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,45),(1,45),(1,45),(1,40)],
  [(7,36),(0,36),(4,36),(6,36),(6,36),(4,36),(6,36),(2,36),(7,36),(5,36),(1,36),
   (1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),
   (1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,45),(1,45),(1,45),(1,40)],
  [(4,36),(4,36),(7,36),(1,36),(7,36),(5,36),(7,36),(4,36),(6,36),(3,36),(1,36),
   (1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),
   (1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,36),(1,45),(1,45),(1,45),(1,40)]][v.val]!

def block (v : Mode) (y : Row) := first v (pack (rest v) y)

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

theorem sizes (v : Mode) :
    pre v≤7 ∧ launchTime v≤72 ∧ (pre v=7 → launchTime v=72) ∧
    launchTime v+19=13*pre v ∧ after v+pre v=41 := by decide +revert +kernel

theorem marks (v : Mode) (m : Label) (b : Bool) :
    report v m b ↔ pre v=7 ∧ enter v m b=0 := by
  unfold report
  decide +revert +kernel

theorem lengthRest (v : Mode) : elapsed (rest v)=509373 := by decide +revert +kernel

theorem writes (v : Mode) (m : Label) (b : Bool) :
    execute (rest v) (startPhase v m b)=packet (next v m b) := by decide +revert +kernel

end Rule30.ForwardLoom.B75.Quartet
