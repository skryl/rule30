import Rule30.DoubleTapePentRadixShiftCell

/-! On head h and length flag j the new word is either 1uv
or uv with zero padding. A low head leaves only the pending bit.
The one-bit literal v goes to the second or third write depending
on j, with no additional copy on the western tape. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Hub (first second)
open Pair (bits)
open Three (output)
open Toggle (routeIn)

abbrev Data := Bool × Bool
def left (h j u : Bool) := j || (h && u)
def middle (h j u v : Bool) := h && (if j then u else v)
def right (h j v : Bool) := h && j && v
def store (h j u v : Bool) := bits (left h j u) (middle h j u v) (right h j v)
def write (d : Data) (i : Value) := store (first i) (second i) d.1 d.2

def pinA (h j : Bool) : Value := [0,3,6,7][2*h.toNat+j.toNat]!
def pinB (h j u : Bool) : Value := [3,3,7,7,2,4,5,0][4*h.toNat+2*j.toNat+u.toNat]!
def pinC (x y z : Bool) : Value := [0,0,1,0,2,3,4,5][4*x.toNat+2*y.toNat+z.toNat]!
def pick (h j u v : Bool) := pinC (left h j u) (middle h j u v) (right h j v)
def emit1 (h j u : Bool) := bits (left h j u) (h && j) (h && (!j || u))
def emit2 (h j u v : Bool) := bits (middle h j u v) (left h j u) (right h j v)
def emit3 (h j u v : Bool) := bits (right h j v) (left h j u) (middle h j u v)
def hold1 (h j u : Bool) := bits (h && j) (h && (!j || u)) (left h j u)
def hold2 (h j u v : Bool) := bits (left h j u) (right h j v) (middle h j u v)

def pre1 := decode 55 0x1651e846a4a
def post1 := decode 61 0xb1c00435b34f75
def pre2 := decode 53 0xb1bf6cd94b8979
def post2 := decode 61 0x383d9170bd3bc779
def pre3 := decode 53 0x13bff22ea5288e
def post3 := decode 61 0x1c80ffbd2918f772c20d6

set_option maxHeartbeats 50000000
set_option maxRecDepth 9000

theorem sizes : cost pre1=55 ∧ cost pre2=53 ∧ cost pre3=53 ∧
    cost post1=61 ∧ cost post2=61 ∧ cost post3=61 := by decide +kernel

theorem enter1 (i : Value) : apply pre1 (input i)=entry (pinA (first i) (second i)) :=
  by decide +revert +kernel

theorem exit1 (h j u : Bool) :
    apply post1 (entry (Tally.target (pinA h j) u))=entry (routeIn first (emit1 h j u)) :=
  by decide +revert +kernel

theorem enter2 (h j u : Bool) : apply pre2 (output (hold1 h j u))=entry (pinB h j u) :=
  by decide +revert +kernel

theorem exit2 (h j u v : Bool) :
    apply post2 (entry (Cell.target (pinB h j u) v))=entry (routeIn first (emit2 h j u v)) :=
  by decide +revert +kernel

theorem enter3 (h j u v : Bool) : apply pre3 (output (hold2 h j u v))=entry (pick h j u v) :=
  by decide +revert +kernel

theorem exit3 (h j u v : Bool) :
    apply post3 (entry (Tally.target (pick h j u v) false))=entry (routeIn first (emit3 h j u v)) :=
  by decide +revert +kernel

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
