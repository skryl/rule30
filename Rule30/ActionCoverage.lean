import Rule30.Plan.Packed

/-! Eight simultaneous 8192-tick segments of one right-moving program.
The selectors pick one phase per tick. Soundness needs only the range
of the selector and the packed coverage check. -/
namespace Rule30.Cover
open Plan.Packed

def pick (r : Nat) :=
  let a := r >>> 384 &&& 1
  let b := r >>> (256+a) &&& 1
  let k := a+2*b
  k + 4*(r >>> (16*k) &&& 1)

theorem pick_lt (r : Nat) : pick r < 8 := by
  have h (x : Nat) : x &&& 1 ≤ 1 := Nat.and_le_right
  unfold pick
  dsimp only
  have u := h (r >>> 384)
  have v := h (r >>> (256+(r >>> 384 &&& 1)))
  have w := h (r >>> (16*((r >>> 384 &&& 1)+2*(r >>> (256+(r >>> 384 &&& 1)) &&& 1))))
  omega

def sliceKey (s : Nat) :=
  (s >>> 384 &&& 1) ||| ((s >>> 256 &&& 3) <<< 1) |||
  ((s >>> 128 &&& 15) <<< 3) ||| ((s &&& 63) <<< 7)

def key (r : Nat) := sliceKey (r >>> (16*pick r))

def record (r seen : Nat) : Nat → Nat
  | 0 => seen
  | n+1 => record (update 128 r) (seen ||| (1 <<< key r)) n

def advance (r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => advance (update 128 r) n

theorem add (r a b : Nat) : advance r (a+b) = advance (advance r a) b := by
  induction a generalizing r with
  | zero => simp [advance]
  | succ a ih => rw [Nat.succ_add,advance,advance,ih]

theorem covered {r i seen n : Nat} (h : (record r seen n).testBit i = true) :
    seen.testBit i = true ∨ ∃ t < n, key (advance r t) = i := by
  induction n generalizing r seen with
  | zero => exact Or.inl h
  | succ n ih =>
    rw [record] at h
    rcases ih h with hit|⟨t,lt,eq⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at hit
      rcases hit with prior|here
      · exact Or.inl prior
      right
      refine ⟨0,by omega,?_⟩
      simp [Nat.one_shiftLeft,Nat.testBit_two_pow] at here
      exact here
    exact Or.inr ⟨t+1, by omega,eq⟩

def seed : Nat := 0xffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000005555aaaa5555aaaa5555aaaa5555aaaa999933336666cccc999933336666ccccc3c3a5a56969f0f0c3c3a5a56969f0f04eb12dd2c93600ffb14ed22d36c9ff00

def halfway : Nat := 0xffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffaaaa5555aaaa5555aaaa5555aaaa5555999933336666cccc999933336666cccc3c3c5a5a96960f0f3c3c5a5a96960f0fc6393cc3eb1444bb39c6c33c14ebbb44

def finish : Nat := 0xffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000aaaa5555aaaa5555aaaa5555aaaa5555cccc999933336666cccc999933336666f0f0c3c3a5a56969f0f0c3c3a5a56969ff004eb12dd2c93600ffb14ed22d36c9

def wanted := pack (fun i => !(i.testBit 0 || i.testBit 1 || i.testBit 7)) 8192

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
theorem checked : record seed 0 4096 ||| record halfway 0 4096 = wanted := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
theorem first : advance seed 4096 = halfway := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
theorem last : advance halfway 4096 = finish := by decide +kernel

theorem returns : advance seed 8192 = finish := by
  rw [show 8192=4096+4096 by rfl,add,first,last]

theorem reaches {i : Nat} (lt : i < 8192)
    (a : i.testBit 0 = false) (b : i.testBit 1 = false) (d : i.testBit 7 = false) :
    ∃ t < 8192, key (advance seed t) = i := by
  have hit : (record seed 0 4096 ||| record halfway 0 4096).testBit i = true := by
    rw [checked,wanted,pack_bit,a,b,d]
    simp [lt]
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with h|h
  · rcases covered h with z|⟨t,l,r⟩
    · simp at z
    exact ⟨t,by omega,r⟩
  rcases covered h with z|⟨t,l,r⟩
  · simp at z
  refine ⟨4096+t,by omega,?_⟩
  rw [add,first,r]

end Rule30.Cover
