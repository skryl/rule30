import Rule30.WatchHeadCanalDualClock

/-! Two possible alignments of the 28-cell carrier cover every
nine-cell profile that can have two high contacts four ticks apart.
Changing just the first high at its actual time makes the next
fourteen-tick westward column opposite, without any assumption on
the upper suffix. -/
namespace Rule30.Cable.Dual.Guard
open Center.Reverse (word invert)
open Watched.Control.Motion.Vault.Ray (walk)

def phase (b : Bool) := if b then 1 else 2
def plate (b : Bool) := if b then 0x1062d93f else 0x116c9f83

def undo (x : Nat) : Nat → Nat → Nat
  | 0, d => d
  | t+1, d => undo x t (invert d (walk x t%4) 28%2^28)

def preimage (b : Bool) (x : Nat) := undo x 4 (plate b%2^28)

def passed (b : Bool) (x : Nat) :=
  walk (preimage b x+2^28*(x-1)) 14%512==(walk (plate b) 10%512 ^^^ 256)

def select (x : Nat) := passed true x

set_option maxRecDepth 6200 in
set_option maxHeartbeats 3000000 in
theorem tested : ∀ x : Fin 512,x.val%2=1 → walk x.val 4%2=1 → passed (select x.val) x.val=true := by
  decide +kernel

end Rule30.Cable.Dual.Guard
