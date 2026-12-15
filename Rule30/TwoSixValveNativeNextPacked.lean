import Rule30.TwoSixValveNativeNext

/-!
Check sixteen trajectories in parallel using 16 bits per spatial
site. The lane mask for age bit j advances precisely those lanes
whose launch dates contain that bit. All numeric constants are
verified below from the scalar fixture definitions.
-/
namespace Rule30.Two.Six.Valve.Native.Next.Batch
open Plan.Packed (bit update_bit)
set_option exponentiation.threshold 512
open Packet (evolve)

def base : Nat :=
  0xffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffff0000ffff0000fffffff05beeaf7e50f5c1baf95c
def dest : Nat :=
  0xffffffffffff0000ffffffff00000000ffffffffffff0000ffffffffffffffff000ffff0ffff000ffff0a41e50805be0af70a4650b05914168090de1
def mask (i : Nat) :=
  [65535,0,65535,65535,0,0,65535,15,23521,20623,23445,26031,31004][i]! *
    ((2^480-1)/65535)

def sweep (r : Nat) : Nat → Nat
  | 0 => r
  | t+1 => sweep (Plan.Packed.update 16 r) t

def select (r i : Nat) := r ^^^ ((sweep r (2^i) ^^^ r) &&& mask i)

def launch : Nat → Nat
  | 0 => base
  | i+1 => select (launch i) i

def age (c : Case) : Nat → Nat
  | 0 => 0
  | i+1 => age c i + if (date c).testBit i then 2^i else 0

structure Tracks (r : Nat) (c : Case) (a : Nat) : Prop where
  bound : a<2^30
  eq : ∀ j : Nat, bit 16 r j c.val=a.testBit j

variable {r a : Nat} {c : Case}

private theorem initial (r : Nat) (a : Nat) (c : Case)
    (b : r<2^480) (p : a<2^30)
    (e : ∀ j : Fin 30, bit 16 r j.val c.val=a.testBit j.val) : Tracks r c a := by
  refine ⟨p,?_⟩
  intro j
  by_cases l : j<30
  · exact e ⟨j,l⟩
  rw [bit,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide) (by omega)))]

set_option maxHeartbeats 3000000 in
theorem initial_tracks (c : Case) : Tracks base c (start c) := by
  apply initial _ _ _ (by decide)
  · decide +revert +kernel
  decide +revert +kernel

set_option maxHeartbeats 3000000 in
theorem final_tracks (c : Case) : Tracks dest c (word c) := by
  apply initial _ _ _ (by decide)
  · decide +revert +kernel
  decide +revert +kernel

set_option maxHeartbeats 5000000 in
theorem mask_bits (i : Fin 13) (c : Case) (j : Fin 30) :
    bit 16 (mask i.val) j.val c.val=(date c).testBit i.val := by decide +revert +kernel

theorem Tracks.step (h : Tracks r c a) : Tracks (Plan.Packed.update 16 r) c (Plan.Packed.update 1 a) := by
  constructor
  · exact Nat.xor_lt_two_pow h.bound (Nat.or_lt_two_pow
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h.bound)
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h.bound))
  intro j
  rw [update_bit,h.eq,h.eq,h.eq]
  rw [show (Plan.Packed.update 1 a).testBit j=bit 1 (Plan.Packed.update 1 a) j 0 by simp [bit]]
  rw [update_bit]
  simp only [bit,Nat.one_mul,Nat.add_zero]

theorem Tracks.after (h : Tracks r c a) (t : Nat) :
    Tracks (sweep r t) c (evolve a t) := by
  induction t generalizing r a with
  | zero => exact h
  | succ t ih => exact ih h.step

theorem Tracks.selective (h : Tracks r c a) {i : Nat} (l : i<13) :
    Tracks (select r i) c (evolve a (if (date c).testBit i then 2^i else 0)) := by
  have u := h.after (2^i)
  constructor
  · split
    · exact u.bound
    exact h.bound
  intro j
  rw [bit,select,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor]
  change (bit 16 r j c.val ^^ ((bit 16 (sweep r (2^i)) j c.val ^^ bit 16 r j c.val) &&
    bit 16 (mask i) j c.val))=_
  rw [h.eq,u.eq]
  by_cases b : j<30
  · rw [mask_bits ⟨i,l⟩ c ⟨j,b⟩]
    cases (date c).testBit i <;> simp [evolve,Bool.xor_left_comm]
    exact (show ∀ p q : Bool, (p ^^ (q ^^ p))=q by decide) _ _
  have v := Nat.pow_le_pow_right (show 0<2 by decide) (show 30≤j by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.bound v),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.bound v)]
  split
  · simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.bound v)]
  simp [evolve,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.bound v)]

private theorem add (a i j : Nat) : evolve a (i+j)=evolve (evolve a i) j := by
  induction i generalizing a with
  | zero => simp [evolve]
  | succ i ih => rw [Nat.succ_add,evolve,evolve,ih]

theorem launch_tracks (c : Case) (n : Nat) (b : n≤13) :
    Tracks (launch n) c (evolve (start c) (age c n)) := by
  induction n with
  | zero => exact initial_tracks c
  | succ n ih =>
    rw [age,add]
    exact (ih (by omega)).selective (by omega)

theorem dates (c : Case) : date c<2^13 ∧ age c 13=date c := by decide +revert +kernel

end Rule30.Two.Six.Valve.Native.Next.Batch
