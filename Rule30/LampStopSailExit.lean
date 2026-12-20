import Rule30.LampStopSailRun
import Rule30.TritWire

/-!
The displayed cursor has a physical control path. One extra bit
from the preceding swap is needed here. A bare sixteen-site trit
would leave its eastern continuation unconstrained at a crucial step.
Use the three-tick bounds on arbitrary continuations for both packets.
-/
namespace Rule30.LampStop.Sail
open Packet Plan.Packed TritLatch
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 400

def widths (n a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let m := n-loss ((a >>> (n-6)) &&& 63)
    m::widths m (evolve (a &&& ones n) 3) k

theorem sizes (n a k : Nat) : (widths n a k).length=k := by
  induction k generalizing n a with
  | zero => rfl
  | succ k ih => rw [widths,List.length_cons,ih]

def entering (p : Bool) := trit.prepend 0 (trit.state (stateBit (!p)))
def extended (p : Bool) := if p then 0x08710 else 0x19210
def entire (p : Bool) := trit.prepend 0 (extended p)
def middle (p : Bool) := evolve (entire p) 2
def changed (p : Bool) := middle p ^^^ 2^330
def flight (p : Bool) := evolve (changed p) 1

theorem previousOK (p : Bool) :
    check (extended p) 17 342 (entering p) (widths 342 (entering p) 72)=true := by
  cases p <;> decide +kernel

theorem exitOK (p : Bool) :
    check (trit.state (stateBit p)) 16 337 (flight p) (widths 337 (flight p) 71)=true := by
  cases p <;> decide +kernel

theorem approachOK (p : Bool) : remainderOK 339 (changed p)=true := by
  cases p <;> decide +kernel

def flip (x : Row) : Row := fun i => if i=117 then !x i else x i

variable {x : Row} {p : Bool}

theorem extra (g : Has x (-105) 342 (entering p)) :
    Has (run x 216) 111 17 (extended p) := by
  have h := g.checked (previousOK p)
  rw [sizes] at h
  exact h

theorem replace (h : Has x (-215) 343 (entire p)) :
    Has (flip (run x 2)) (-213) 339 (changed p) := by
  have q : Has (run x 2) (-213) 339 (middle p) := h.after 2 (by decide)
  intro i l
  rw [changed,Nat.testBit_xor,Nat.testBit_two_pow,q i l,flip]
  by_cases e : i=330
  · subst i
    simp
  rw [decide_eq_false (by omega),Bool.xor_false,if_neg (by omega)]

theorem reversing (h : Has x (-213) 339 (changed p)) :
    Has (run x 214) 1 16 (trit.state (stateBit p)) := by
  have a : Has (run x 1) (-212) 337 (flight p) := h.after 1 (by decide)
  have g := a.checked (exitOK p)
  rw [sizes,←run_add] at g
  exact g

theorem cursorBit (h : Has x (-215) 343 (entire p)) :
    run x 2 117=(!p) := by
  have a : Has (run x 2) (-213) 339 (middle p) := h.after 2 (by decide)
  have g := a 330 (by decide)
  change _=run x 2 117 at g
  rw [←g]
  cases p <;> decide +kernel

end Rule30.LampStop.Sail
