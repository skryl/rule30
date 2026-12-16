import Rule30.DoubleTapePentRadixTripleExample

/-! Two independent data streams. The old head enables both literals,
stays present in the packet until the last gate and disables every
write on an empty turn. All 16 gates use the same contact schedule. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Hub (first shift)
open Pair (bits digits)
open Three (output)
open Toggle (routeIn)

abbrev Data := Bool × Bool
def store (g : Gate) (h u v : Bool) := bits (h && u) (h && v) (h && eval g u v)
def write (g : Gate) (d : Data) (i : Value) := store g (first i) d.1 d.2
def pinA (h : Bool) : Value := if h then 1 else 0
def pinB (h u : Bool) : Value := if h then (if u then 2 else 1) else 0
def pinC (h u v : Bool) : Value :=
  if h then (if u then (if v then 4 else 3) else (if v then 2 else 1)) else 0

def emit1 (h u : Bool) := bits (h && u) h false
def emit2 (h u v : Bool) := bits (h && v) h (h && u)
def emit3 (g : Gate) (h u v : Bool) := bits (h && eval g u v) (h && u) (h && v)
def hold1 (h u : Bool) := bits h false (h && u)
def hold2 (h u v : Bool) := bits h (h && u) (h && v)

def pre1 := decode 55 0xc548921718
def post1 := decode 61 0x11cb7b04aa56abe5dd
def pre2 := decode 53 0x11cb7b04aa565d8149
def post2 := decode 61 0x63fbad3a336ca65
def pre3 := decode 53 0x13bfefa663291b
def post3 (g : Gate) := decode 61 [
 0x1fa2a1cf67b6ef5e5,0x383d9170b86192d3,0x1fa2a1cf67b6f89cc,
 0x1fa2a1cf67b6f584a,0x11cb7b04aa573abb8a,0x11cb7b04aa56a6e516,
 0x5a161ec79e553952eb8,0x1fa2a1cf67b854922,0x1fa2a1cf67b649b2a,
 0x11cb7b04aa5676c97a,0x1fa2a1cf67b6277f1,0xa0275329fd09dc3d2b,
 0x5a161ec79e55394c32e,0x32ac7150490ff035d507,0x5a161ec79e5539429b1,
 0x1fa2a1cf67b8db207][g.val]!

set_option maxHeartbeats 40000000
set_option maxRecDepth 9000

theorem sizes : cost pre1=55 ∧ cost pre2=53 ∧ cost pre3=53 ∧ cost post1=61 ∧ cost post2=61 :=
  by decide +kernel

theorem last_size (g : Gate) : cost (post3 g)=61 := by decide +revert +kernel

theorem enter1 (i : Value) : apply pre1 (input i)=entry (pinA (first i)) :=
  by decide +revert +kernel

theorem exit1 (h u : Bool) :
    apply post1 (entry (Tally.target (pinA h) u))=entry (routeIn first (emit1 h u)) :=
  by decide +revert +kernel

theorem enter2 (h u : Bool) : apply pre2 (output (hold1 h u))=entry (pinB h u) :=
  by decide +revert +kernel

theorem exit2 (h u v : Bool) :
    apply post2 (entry (Tally.target (pinB h u) v))=entry (routeIn first (emit2 h u v)) :=
  by decide +revert +kernel

theorem enter3 (h u v : Bool) : apply pre3 (output (hold2 h u v))=entry (pinC h u v) :=
  by decide +revert +kernel

theorem exit3 (g : Gate) (h u v : Bool) :
    apply (post3 g) (entry (Tally.target (pinC h u v) false))=entry (routeIn first (emit3 g h u v)) :=
  by decide +revert +kernel

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
