import Rule30.Quad.CommandFast

/-!
One growing register and forty distinct first-response times.
Each test differs from the ordinary orbit in one site at instruction
15. All selected sites lie above the finite initial data, through
site 2701. No subsequent interventions are used.
-/
namespace Rule30.Quad.Command.Lag
open Compact (Suffix)
open Fresh (assign)

def P : Program := ⟨.imply,[]⟩
def x := seed P true 19
def start := run x (15*272)
def store := history P (payload true 19) 15

def address (n : Nat) := ([42,65,96,122,152,214,256,278,435,510,
    558,594,771,835,880,917,939,1085,1113,1136,1187,1211,
    1290,1329,1366,1396,1427,1472,1536,1577,1620,1789,
    1883,1911,2057,2088,2113,2141,2186,2701][n]?).getD 0

def modified (n : Nat) := store ^^^ 2^(address n-1)

def traceBits (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (a.testBit 6).toNat + 2*(match fast .imply a with
      | 0 => traceBits 0 k
      | m+1 => traceBits (m+1) k)

theorem traceStep (a k : Nat) : traceBits a (k+1) =
    (a.testBit 6).toNat + 2*traceBits (fast .imply a) k := by
  rw [traceBits]; cases fast .imply a <;> rfl

def checkBit (n : Nat) :=
  traceBits (modified n) (n+2) = 2^(n+1)-1

instance (n : Nat) : Decidable (checkBit n) := by unfold checkBit;infer_instance

set_option maxRecDepth 60000
set_option maxHeartbeats 20000000

private theorem test0 : checkBit 0 := by decide +kernel
private theorem test1 : checkBit 1 := by decide +kernel
private theorem test2 : checkBit 2 := by decide +kernel
private theorem test3 : checkBit 3 := by decide +kernel
private theorem test4 : checkBit 4 := by decide +kernel
private theorem test5 : checkBit 5 := by decide +kernel
private theorem test6 : checkBit 6 := by decide +kernel
private theorem test7 : checkBit 7 := by decide +kernel
private theorem test8 : checkBit 8 := by decide +kernel
private theorem test9 : checkBit 9 := by decide +kernel
private theorem test10 : checkBit 10 := by decide +kernel
private theorem test11 : checkBit 11 := by decide +kernel
private theorem test12 : checkBit 12 := by decide +kernel
private theorem test13 : checkBit 13 := by decide +kernel
private theorem test14 : checkBit 14 := by decide +kernel
private theorem test15 : checkBit 15 := by decide +kernel
private theorem test16 : checkBit 16 := by decide +kernel
private theorem test17 : checkBit 17 := by decide +kernel
private theorem test18 : checkBit 18 := by decide +kernel
private theorem test19 : checkBit 19 := by decide +kernel
private theorem test20 : checkBit 20 := by decide +kernel
private theorem test21 : checkBit 21 := by decide +kernel
private theorem test22 : checkBit 22 := by decide +kernel
private theorem test23 : checkBit 23 := by decide +kernel
private theorem test24 : checkBit 24 := by decide +kernel
private theorem test25 : checkBit 25 := by decide +kernel
private theorem test26 : checkBit 26 := by decide +kernel
private theorem test27 : checkBit 27 := by decide +kernel
private theorem test28 : checkBit 28 := by decide +kernel
private theorem test29 : checkBit 29 := by decide +kernel
private theorem test30 : checkBit 30 := by decide +kernel
private theorem test31 : checkBit 31 := by decide +kernel
private theorem test32 : checkBit 32 := by decide +kernel
private theorem test33 : checkBit 33 := by decide +kernel
private theorem test34 : checkBit 34 := by decide +kernel
private theorem test35 : checkBit 35 := by decide +kernel
private theorem test36 : checkBit 36 := by decide +kernel
private theorem test37 : checkBit 37 := by decide +kernel
private theorem test38 : checkBit 38 := by decide +kernel
private theorem test39 : checkBit 39 := by decide +kernel

theorem values (n : Nat) (lt : n<40) : checkBit n := by
  match n with
  | 0 => exact test0
  | 1 => exact test1
  | 2 => exact test2
  | 3 => exact test3
  | 4 => exact test4
  | 5 => exact test5
  | 6 => exact test6
  | 7 => exact test7
  | 8 => exact test8
  | 9 => exact test9
  | 10 => exact test10
  | 11 => exact test11
  | 12 => exact test12
  | 13 => exact test13
  | 14 => exact test14
  | 15 => exact test15
  | 16 => exact test16
  | 17 => exact test17
  | 18 => exact test18
  | 19 => exact test19
  | 20 => exact test20
  | 21 => exact test21
  | 22 => exact test22
  | 23 => exact test23
  | 24 => exact test24
  | 25 => exact test25
  | 26 => exact test26
  | 27 => exact test27
  | 28 => exact test28
  | 29 => exact test29
  | 30 => exact test30
  | 31 => exact test31
  | 32 => exact test32
  | 33 => exact test33
  | 34 => exact test34
  | 35 => exact test35
  | 36 => exact test36
  | 37 => exact test37
  | 38 => exact test38
  | 39 => exact test39
  | k+40 => omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 60000000 in
theorem initial_bits : traceBits (payload true 19) 89 = 2^88-1 := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem located : ∀ i : Fin 40,
    let j := address i.val
    42+22*i.val≤j ∧ j≤2701 ∧
    (i.val<39 → j+22≤address (i.val+1)) ∧ store.testBit (j-1)=true := by decide +kernel

end Rule30.Quad.Command.Lag
