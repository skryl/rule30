import Rule30.QuickStopFreeFreshRoute

/-! Predict the next trial from part of sites 21 through 29.
The masks index all nine-bit patterns, low site first. -/
namespace Rule30.Quick.Stop.Free.Port.Look
open Fresh

def sign (x : Row) := x 23 && x 24 && !x 27 && !x 28 && x 29
def prediction (x : Row) := if sign x then (if x 25 then 125 else 39) else 0
def result (x : Row) := if delay x=0 then 0 else operand x

def forecast (z : Nat) :=
  if z.testBit 2 && z.testBit 3 && !z.testBit 6 && !z.testBit 7 && z.testBit 8
    then (if z.testBit 4 then 125 else 39) else 0
def actual (z : Nat) := if choose (z%128)=0 then 0 else z%128

def target : Nat → Nat
  | 0 => 0xc6d7c657c6d7d657c6d7c657c6d7d657c6d7c657c6d7d657c6d7c657c6d7d657c6d7c657c6d7d657c6d7c657c6d7d657c6d7c657c6d7d657c6d7c657c6d7d657
  | 39 => 0x8000000000000000000000000000000080000000000000000000000000000000800000000000000000000000000000008000000000
  | _ => 0x20000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000020000000000000000000000000000000

def wrong : Nat → Nat
  | 0 => 0xf000f000f000f0000000000000000000000000000000000000000000000000000000000000000000
  | 39 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffff0fffffff0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _ => 0xffffffffffffffffffffffffffffffffffffffffffffffff0fffffff0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def edited : Nat :=
  0x80000000000080008000000000008000800000000000800000000000000000008000000000008000800000000000800080000000000080008000000000008000

def positive : Nat :=
  0x392839a8392829a8392839a8392829a8392839a8392829a8392839a8392829a8392839a8392829a8392839a8392829a8392839a8392829a8392839a8392829a8

def mask (z : Nat) := packed 9 (fun _ => z) 16

def pull (z : Nat) : Nat → Nat
  | 0 => z
  | r+1 => pre 13 (pull z r) ((0x66f:Nat).testBit (phase (r+1))).toNat

def miss (z : Nat) := mask (target 0) &&& pull z 11
def bad (c : Nat) := mask (wrong c) &&& miss (mask (target c))

def Case (c : Nat) := c=0 ∨ c=39 ∨ c=125

variable {c : Nat}

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

theorem tables (v : Case c) : ∀ z : Fin 512,
    (actual z.val=c → (target c).testBit z.val=true) ∧
    (forecast z.val≠c → (wrong c).testBit z.val=true) := by
  rcases v with rfl|rfl|rfl <;> decide +kernel

theorem edits : ∀ z : Fin 512,
    ((z.val%64=15 ∨ z.val%64=63) → z.val/64≠4 → edited.testBit z.val=true) ∧
    (choose (z.val%128)≠0 → positive.testBit z.val=true) := by
  decide +kernel

theorem blocked (v : Case c) : miss (miss (miss (bad c)))=0 := by
  rcases v with rfl|rfl|rfl <;> decide +kernel

theorem veto : mask edited &&& pull (mask positive) 11=0 := by
  decide +kernel

end Rule30.Quick.Stop.Free.Port.Look
