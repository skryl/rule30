import Rule30.PortWriteReturn

/-!
Compute the low bits of a fixed pair of cards. The right-hand side
is symbolic and arbitrary beyond the supplied precision.
-/
namespace Rule30.PortWrite.Packed
open Plan.Packed (pack pack_bit pack_lt)

def Fits (v : Bits) (x n : Nat) : Prop := ∀ i<n, v i=x.testBit i

variable {v : Bits} {x n : Nat}

theorem packed (v : Bits) (n : Nat) : Fits v (pack v n) n := by
  intro i hi
  rw [pack_bit,decide_eq_true hi,Bool.true_and]

theorem Fits.low (h : Fits v x n) : pack v n=x%2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack_bit,Nat.testBit_mod_two_pow]
  by_cases a : i<n
  · rw [h _ a]
  rw [decide_eq_false a,Bool.false_and,Bool.false_and]

def push (b : Bool) (x : Nat) := (x <<< 1) ||| b.toNat

def advance (b : Bool) (x : Nat) := push b x ^^^ (x ||| (x >>> 1))

theorem push_zero (b : Bool) (x : Nat) : (push b x).testBit 0=b := by
  cases b <;> simp [push,Nat.testBit_or,Nat.testBit_shiftLeft]

theorem push_succ (b : Bool) (x i : Nat) : (push b x).testBit (i+1)=x.testBit i := by
  cases b <;> simp [push,Nat.testBit_or,Nat.testBit_shiftLeft]
  rw [Nat.testBit_lt_two_pow (show 1 < 2^(i+1) by have q : i+1<2^(i+1) := Nat.lt_two_pow_self;omega)]
  simp


theorem Fits.next (h : Fits v x (n+1)) (b : Bool) :
    Fits (after b v) (advance b x) n := by
  intro i hi
  simp only [advance,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
  cases i with
  | zero =>
    rw [push_zero,after,localRule,h _ (by omega),h _ (by omega)]
  | succ i =>
    rw [push_succ,after,localRule,h _ (by omega),h _ (by omega),h _ (by omega)]
    congr 3
    omega

def wait (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => wait (advance true x) k

theorem Fits.held (k : Nat) (h : Fits v x (n+k)) :
    Fits (advanceBy v k) (wait x k) n := by
  induction k generalizing v x with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc] at h
    rw [advanceBy,wait]
    apply ih
    have a : after true v=shield v := by funext i;cases i <;> rfl
    rw [←a]
    exact h.next _

def card (a b : Bool) : Card := ⟨[],6,(a,b)⟩

def write (a b : Bool) (x : Nat) : Nat :=
  let y := wait x 6
  push (localRule a b (y.testBit 0)) (advance b y)


theorem Fits.card (h : Fits v x (n+6)) (a b : Bool) :
    Fits ((card a b).update v) (write a b x) n := by
  cases n with
  | zero => intro i hi;omega
  | succ n =>
    have e := h.held 6
    intro i hi
    dsimp only [write]
    cases i with
    | zero =>
      rw [push_zero]
      change localRule a b (advanceBy v 6 0)=_
      rw [e 0 (by omega)]
    | succ i =>
      rw [push_succ]
      exact e.next b i (by omega)

end Rule30.PortWrite.Packed
