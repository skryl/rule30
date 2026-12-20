import Rule30.HiddenFollowPhaseBridgeInput

/-!
A single live bit inside command one. At the sampling time it
is 519 rays east of the outgoing state. A second certificate
allows this one bit to be freely assigned before continuing.
-/
namespace Rule30.HiddenFollow.Phase.Tap
open HiddenTile HiddenTile.Relay
open TagRelay.Sixteen
open Plan.Packed (update)

def value (s : State) := decide (s≠State.high)
def start (s : State) := 517-s.phase
def width : State → Nat
  | .base => 550
  | .low => 557
  | .high => 601

def add (s : State) := if s=State.low then 1 else 0
def mask (s : State) := if s=State.low then 0xf7d7f5d7f7d7f5d7 else 0xe6c6a4c66684a4c6
def room (s : State) := width s-2+add s
def edit (q : Nat) (d : Bool) := Cascade.change (update 1 q) 519 d
def out (d : Bool) := if d then State.high else State.base
def delay (d : Bool) := if d then 383 else 391

def before (s : State) (q token : Nat) :=
  Ending.check (width s) q (start s) (span true+s.width) (seed s true)
    0xffffffffffffffff token &&
  Ending.pass (width s) q 0xffffffffffffffff (add s) (mask s) &&
  decide ((update 1 q).testBit 519=value s ∧ 519<room s)

def after (s : State) (q : Nat) (d : Bool) (token : Nat) :=
  clear (delay d) 531 (edit q d) &&
  Ending.check (out d).width (out d).code (delay d) (room s) (edit q d) (mask s) token

end Rule30.HiddenFollow.Phase.Tap
