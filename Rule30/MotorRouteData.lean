import Rule30.MotorTripleTable
import Rule30.QuickLibrarySteerHeard

/-!
Four literal cells in the growing register. A and B compute an address.
X and Y are independent data at the two addresses. All statements about
these inputs permit any finite suffix beyond a fixed guard.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Route

set_option exponentiation.threshold 512

def input (a b x y : Bool) (u : Nat) :=
  0x57ee79af357c02a2191075d7d967c829111632bcdfa39 +
  2^59*a.toNat + 2^61*b.toNat + 2^81*x.toNat + 2^110*y.toNat + 2^420*u

def select (a b x y : Bool) := if a && b then y else x

/-- Payload immediately after the fourth return. Only the diagnostic
launch changes bit 31 here. -/
def stored (a b x y e : Bool) (u : Nat) :=
  change e 31 (state (input a b x y u) 4)

/-- Extra full resets after the fourth one. -/
def extra (a b e : Bool) : Nat := if (a && b) ^^ e then 6 else 4

/-- Number of live eleven-tick passes after the fourth reset and before
the readout pass. The edit can change the number of resets even when it
does not change the duration. -/
def duration (a b e : Bool) : Nat := if a && b && !e then 27 else 23

variable {i j n x₁ x₂ : Nat}

theorem state_low (k : Nat) (h : x₁%2^(n+24*k)=x₂%2^(n+24*k)) :
    state x₁ k%2^n=state x₂ k%2^n := by
  induction k generalizing x₁ x₂ with
  | zero => exact h
  | succ k ih =>
    apply ih (x₁:=payload x₁) (x₂:=payload x₂)
    apply Triple.truncate
    rwa [show n+24*k+24=n+24*(k+1) by omega]

theorem input_low (a b x y : Bool) (u : Nat) :
    input a b x y u%2^420=input a b x y 0%2^420 := by
  unfold input
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_mul_mod_self_left]

theorem stored_low (a b x y e : Bool) (u : Nat) :
    stored a b x y e u%2^324=stored a b x y e 0%2^324 :=
  mod_change (state_low 4 (input_low a b x y u)) e 31

theorem literal_bits (a b x y : Bool) (u : Nat) :
    let w := input a b x y u
    w.testBit 59=a ∧ w.testBit 61=b ∧ w.testBit 81=x ∧ w.testBit 110=y := by
  have h := input_low a b x y u
  dsimp only
  rw [mod_bits h (show 59<420 by decide),mod_bits h (show 61<420 by decide),
    mod_bits h (show 81<420 by decide),mod_bits h (show 110<420 by decide)]
  cases a <;> cases b <;> cases x <;> cases y <;> decide +kernel

theorem fourth (a b x y : Bool) (u : Nat) :
    (state (input a b x y u) 4).testBit 31=nand a b := by
  rw [mod_bits (state_low (n:=324) 4 (input_low a b x y u)) (show 31<324 by decide)]
  cases a <;> cases b <;> cases x <;> cases y <;> decide +kernel

set_option maxHeartbeats 1000000 in
/-- The two original data bits can still be read as raw cells when
the controller reaches its eighth reset. The address is a raw cell too. -/
theorem eighth (a b x y e : Bool) (u : Nat) :
    let w := state (stored a b x y e u) 4
    w.testBit 1=((a && b) ^^ e) ∧ w.testBit 226=x ∧ w.testBit 224=y := by
  have h := state_low (n:=228) 4 (stored_low a b x y e u)
  dsimp only
  rw [mod_bits h (show 1<228 by decide),mod_bits h (show 226<228 by decide),
    mod_bits h (show 224<228 by decide)]
  cases a <;> cases b <;> cases x <;> cases y <;> cases e <;> decide +kernel

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Route
