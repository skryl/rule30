import Rule30.Quad.HiddenTape
import Rule30.WatchHeadRenewReturn

/-!
A five-cell register under the hidden tape. Every 736 ticks one
upper target and one lower target change, and the hand reverses.
The lower choice uses a single upper bit on one phase and equality
of the two upper bits on the other.
-/
namespace Rule30.HeadRates
open Packet (evolve)
open Plan.Packed (join ones)
open Quad.Hidden (code)

structure Bits where
  x : Bool
  y : Bool
  q : Bool
  r : Bool
  s : Bool
  deriving DecidableEq

namespace Bits

def word (b : Bits) := 0x2dfde0+b.x.toNat+2*b.y.toNat+
    4*b.q.toNat+8*b.r.toNat+16*b.s.toNat

def pick (b : Bits) := if b.s then b.q==b.r else b.q

def mode (b : Bits) := b.q ^^ b.r ^^ b.s

def next (b : Bits) : Bits :=
  ⟨b.x ^^ b.pick,b.y ^^ !b.pick,b.q ^^ !b.s,b.r ^^ b.s,!b.s⟩

theorem retained (b : Bits) : b.next.mode=b.mode := by
  cases b
  simp [mode,next,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem choices (b : Bits) :
    b.pick=(if b.s then b.mode else b.q) ∧
    b.next.pick=(if b.s then b.q else b.mode) := by
  rcases b with ⟨x,y,q,r,s⟩
  cases q <;> cases r <;> cases s <;> exact ⟨rfl,rfl⟩

end Bits

def brief (w : Nat) := evolve (join 1 26 w (code false)) 23 &&& ones 26

def loop (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => brief (loop w n)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 5000 in
private theorem check :
    ∀ x y q r s : Bool, let b := Bits.mk x y q r s
      loop b.word 32=b.next.word := by
  decide +kernel

theorem result (b : Bits) : loop b.word 32=b.next.word :=
  check b.x b.y b.q b.r b.s

end Rule30.HeadRates
