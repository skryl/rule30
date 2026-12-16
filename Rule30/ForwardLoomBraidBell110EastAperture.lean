import Rule30.ForwardLoomBraidBell110EastQuiet

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Plan.Packed (join bit ones)
open Packet (evolve)
open Trio (laneRun flat free)

abbrev Key := Fin 10
def age (i : Key) := if i.val<3 then i.val else if i.val<9 then i.val-1 else 1
def offset (i : Key) : Nat := if i.val=9 then 3 else 2
def width (i : Key) := if i.val<3 then 3 else if i.val<9 then 5 else 4
def symbol (i : Key) := if i.val<3 then 5 else if i.val<9 then 19 else 6
def place (i : Key) := age i+offset i
def date (i : Key) := 10-age i

def grid (v : Nat) := join 256 11 (flat 256 1130 11) (join 256 8 (free 256 8) (flat 256 v 7))
def line (v t : Nat) := laneRun 256 (grid v) t
def cell (r i : Nat) := r >>> (256*i)
def accept (r : Nat) := (cell r 3 &&& cell r 2) ||| ((cell r 3 ^^^ ones 256) &&& cell r 4)
def seen (r i s : Nat) : Nat → Nat
  | 0 => ones 256
  | n+1 => seen r i s n &&& (cell r (i+n) ^^^ (if s.testBit n then 0 else ones 256))
def checkSignal (v : Nat) (i : Key) :=
  let signal := seen (line v (date i)) (place i) (symbol i) (width i)
  agree 256 (accept (line v 10) ||| (signal ^^^ ones 256)) (ones 256)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
theorem covers : ∀v : Fin 128,∀i : Key,checkSignal v.val i=true := by decide +kernel

theorem fits : ∀i : Key,place i+width i+2*date i≤26 := by decide +kernel

end Rule30.ForwardLoom.Braid.Bell110Dock.East
