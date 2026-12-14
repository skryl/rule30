import Rule30.LookupData

/-!
Check 4,116 selected columns and all cyclic rotations of their 16-bit
traces. The packed union has a set bit for every possible truth table.
The eight batches keep the kernel memory bound modest.
-/
namespace Rule30.Lookup
set_option Elab.async false
open Plan.Packed
set_option maxHeartbeats 30000000
set_option maxRecDepth 5000

def atIndex (i : Nat) : Nat := (positions >>> (16*i)) &&& 65535

def trace (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => trace j n ||| (((line n >>> j) &&& 1) <<< n)

def rotate (x d : Nat) : Nat := ((x ||| (x <<< 16)) >>> d) &&& 65535

def ring (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ring x n ||| (1 <<< rotate x n)

def cover (a : Nat) : Nat → Nat
  | 0 => ring (trace (atIndex a) 16) 16
  | n+1 => cover a n ||| cover (a + 2^n) n

theorem block0 : cover 0 9 = group0 := by decide +kernel
theorem block1 : cover 512 9 = group1 := by decide +kernel
theorem block2 : cover 1024 9 = group2 := by decide +kernel
theorem block3 : cover 1536 9 = group3 := by decide +kernel
theorem block4 : cover 2048 9 = group4 := by decide +kernel
theorem block5 : cover 2560 9 = group5 := by decide +kernel
theorem block6 : cover 3072 9 = group6 := by decide +kernel
theorem block7 : cover 3584 9 = group7 := by decide +kernel

theorem all : group0 ||| group1 ||| group2 ||| group3 ||| group4 ||| group5 ||| group6 ||| group7 ||| cover 4096 5 = ones 65536 := by decide +kernel

end Rule30.Lookup
