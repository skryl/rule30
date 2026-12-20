import Rule30.HiddenFollowCrossInput

/-!
A threshold receiver for an unbounded arrival delay. An immediate
low enters one branch. In the other branch only the first period
of idle effective pairs is used. Even an infinite wait is allowed.
Both branches form fresh pulses carrying the result into a new
program on a shared clock.
-/
namespace Rule30.HiddenFollow.Phase.Deadline
open HiddenTile
open TagRelay.Sixteen
open Plan.Packed (join)

def field := 0x32001624b765115ab3f90f703059a2b5e924fd2d07b5f06fc614be1e220223602cb24775a0dcc1947395276f1cc9a10cc79021fae50738050c939ebb21608122ea86be6387c65888d44db11f139e01bb2f33ac5b98245754d05a02638

def layer : Nat → Nat
  | 0 => field ^^^ (3 <<< 730)
  | t+1 => HiddenTile.tick (2^738*pair (18+t)+layer t)%2^738

def dest (now : Bool) := if now then State.low else State.high
def time (now : Bool) := 522+(dest now).phase
def wait (now : Bool) := if now then 0 else 34
def seed (now : Bool) :=
  if now then join 1 738 (layer 0) State.low.code else layer 34
def size (now : Bool) := if now then 738+State.low.width else 738
def check (now : Bool) (proof : Nat) :=
  let s := dest now
  let n := time now-wait now
  clear n (22+wait now) (seed now) &&
    Ending.check s.width s.code n (size now) (seed now) 0xffffffffffffffff proof

set_option exponentiation.threshold 1000
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem steady : ∀t : Fin 34,layer t.val<2^738 ∧ eff (layer t.val)=pair (22+t.val) ∧
    ∀q : Fin 4,eff q.val=pair (18+t.val) →
      HiddenTile.tick (2^738*q.val+layer t.val)%2^738=layer (t.val+1) := by
  decide +kernel

end Rule30.HiddenFollow.Phase.Deadline
