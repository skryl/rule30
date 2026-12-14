import Rule30.QuickLibrarySealBank

/-!
A 29-ray window includes nine background cells. Duplicating its first
two background columns accounts for all unrepresented inputs. Each
of 64 lanes follows one initial setting of the two commands and the
four literal records. The kernel checks all packed equalities.
-/
namespace Rule30.Quick.Seven.Library.Seal.Card
open Braid Plan.Packed

def stepWord (z : Nat) := update 64 (join 64 29 z ((z >>> 1280) &&& ones 128))

def go (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => go (stepWord z) k

def seed : Nat :=
  0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000ffff0000ffff00000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
def finish : Nat :=
  0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000ffff0000ffff00000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ff0000ffff00ff00f0f0f00ff0f0f0f0cccc33ccccccccccaaaa6955aaaaaaaa
def flipped : Nat :=
  0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000ffff0000ffff00000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff00ffff0000ff00fff00ff0f0f00ff00f3333cc33cccc33cc9996695a69999999

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem end_check : go seed 4608=finish := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem edit_check : go (go seed 95 ^^^ (ones 64 <<< 256)) 4513=flipped := by decide +kernel

end Rule30.Quick.Seven.Library.Seal.Card
