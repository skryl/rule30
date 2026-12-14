import Rule30.WatchCargo
import Rule30.TritLatch

/-!
An 89-cell interface between the twelve-cell counter and the trit
machine. The certificates give lower bounds on the number of known
cells at three-tick intervals. Packet.Has.checked checks them for
all continuations, including the unbounded right word of the counter.
-/
namespace Rule30.Counted
open Packet Plan.Packed Watched.Control.Twelve

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- B B A A B followed by a zero, in order of increasing site. -/
def bridge : Nat := 0xfc7101c40710fc710fc710

/-- An extra block converts the false answer to trit 2, delaying release. -/
def last (long : Bool) : Nat := if long then 3 else 2
def delay (long : Bool) : Nat := if long then 84 else 72
def decode (long q : Bool) : Fin 3 := if q then 1 else if long then 2 else 0

def connect (n x : Nat) := join 1 89 bridge (pack n x)

def crossing : List Nat :=
  [505, 501, 496, 491, 487, 482, 478, 472, 468, 463, 458, 454, 449, 445, 439,
       435, 430, 425, 421, 416]

def terminal : Bool → Bool → List Nat
  | false, false =>
      [449, 445, 441, 436, 433, 428, 424, 420, 415, 411, 407, 401, 397, 391, 388,
       382, 379, 374, 371, 367, 361, 357, 353, 349]
  | false, true =>
      [449, 446, 440, 436, 433, 428, 424, 420, 416, 412, 408, 403, 399, 393, 388,
       382, 378, 373, 369, 363, 358, 354, 351, 347]
  | true, false =>
      [461, 457, 453, 448, 445, 440, 436, 432, 427, 423, 420, 416, 410, 405, 402,
       396, 392, 389, 385, 381, 378, 374, 368, 363, 359, 355, 352, 346]
  | true, true =>
      [461, 458, 452, 448, 445, 440, 436, 432, 428, 424, 420, 415, 411, 405, 401,
       396, 392, 387, 381, 377, 374, 368, 364, 358, 355, 349, 346, 342]

theorem across : ∀ c : Fin 3,
    check (trit.prepend c bridge) (326+89) (326+(89+96))
      (trit.prepend c (connect 8 0)) crossing = true := by decide +kernel

theorem delivered : ∀ (c : Fin 3) (b q : Bool),
    check (trit.prepend c (trit.state (decode b q))) (326+16)
      (326+(89+(12*last b+13))) (trit.prepend c (connect (last b) (pattern q)))
      (terminal b q) = true := by decide +kernel

theorem timed (b q : Bool) : 3*(terminal b q).length = delay b := by
  cases b <;> cases q <;> rfl

theorem paired : ∀ a b : Fin 3,
    let fits (t : Nat) := agree 326 (evolve (trit.prepend a (trit.command b)) t)
      (trit.command a) = true
    fits 60 ∧ fits 72 ∧ fits 84 := by decide +kernel

end Rule30.Counted
