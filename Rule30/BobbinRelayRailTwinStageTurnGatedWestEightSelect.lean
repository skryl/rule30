import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightBatch

/-!
A proved packed lookup for the two descending rank functions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A bit-sliced lookup. Leaf a is used simultaneously by all
lanes whose bits in column k form the address a. -/
def table (cols : Nat → Nat) (f : Nat → Bool) : Nat → Nat → Nat
  | 0, a => if f a then ones side else 0
  | k+1, a =>
    let p := cols k
    ((p ^^^ ones side) &&& table cols f k a) |||
    (p &&& table cols f k (a+2^k))

variable {j : Nat}

theorem evaluate (cols : Nat → Nat) (f : Nat → Bool) (h : j<side)
    (n a x : Nat) (l : x<2^n) (q : ∀i<n,(cols i).testBit j=x.testBit i) :
    (table cols f n a).testBit j=f (a+x) := by
  induction n generalizing a x with
  | zero =>
    have e : x=0 := by rw [Nat.pow_zero] at l;omega
    subst x
    cases g : f a <;> simp [table,g,h]
  | succ n ih =>
    rw [Nat.pow_succ] at l
    rw [table,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,
      q n (by omega),ones_bit,decide_eq_true h]
    by_cases g : x<2^n
    · rw [Nat.testBit_lt_two_pow g,ih a x g (fun i a => q i (by omega))]
      simp
    let y := x-2^n
    have b : y<2^n := by unfold y;omega
    have e : x=2^n+y := by unfold y;omega
    have z (i : Nat) (a : i<n) : (cols i).testBit j=y.testBit i := by
      rw [q i (by omega),e,Nat.testBit_two_pow_add_gt a]
    rw [e,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow b,
      ih (a+2^n) y b z,Nat.add_assoc]
    simp

theorem look (cols : Nat → Nat) (f : Nat → Bool) (h : j<side)
    (n x : Nat) (q : ∀i<n,(cols i).testBit j=x.testBit i) :
    (table cols f n 0).testBit j=f (x%2^n) := by
  have e := evaluate cols f h n 0 (x%2^n) (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.zero_add] at e
  apply e
  intro i a
  rw [q i a,Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
