import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalCollisionLanes

/-! The search uses a parallel XOR scan. Independent kernel
checks impose the actual one-step recurrence on every bit of
both packed histories, including the boundary values. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
open Plan.Packed (ones ones_bit)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5000

def collect (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 =>
    let z := collect x n
    (z ^^^ (z <<< (2 <<< n))) &&& ones 120978

def integrate (b : Bool) (x : Nat) := collect (b.toNat ||| (x <<< 2)) 16

def top (a : Bool) := (if a then ones 120976 else 0) ^^^ stream 0

def one (a b : Bool) := integrate b (top a ||| stream 1)

def two (a b : Bool) := integrate true (one a b ||| top a)

def valid (z x : Nat) (b : Bool) :=
  (atTick z 0 == b) && (((z >>> 2) &&& ones 120976) == ((z ^^^ x) &&& ones 120976))

def verifies (a b : Bool) :=
  valid (one a b) (top a ||| stream 1) b &&
  valid (two a b) (one a b ||| top a) true &&
  (atTick (one a b) 60488 == b) && (atTick (two a b) 60488 == (a ^^ b))

theorem recorded : ∀a b : Bool,verifies a b=true := by decide +kernel

theorem begins {z x : Nat} {b : Bool} (e : valid z x b=true) : atTick z 0=b := by
  rw [valid,Bool.and_eq_true,beq_iff_eq] at e
  exact e.1

theorem evolves {z x : Nat} {b : Bool} (e : valid z x b=true)
    (t : Nat) (l : t<60488) : atTick z (t+1)=(atTick z t ^^ atTick x t) := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at e
  have y := congrArg (fun w : Nat => w.testBit (2*t)) e.2
  simp only [Nat.testBit_and,ones_bit,decide_eq_true (by omega : 2*t<120976),
    Bool.and_true,Nat.testBit_shiftRight,Nat.testBit_xor,show 2+2*t=2*(t+1) by omega] at y
  exact y

theorem topBit (a : Bool) (t : Nat) (l : t<60488) :
    atTick (top a) t=(a ^^ atTick (stream 0) t) := by
  cases a <;> simp [atTick,top,ones_bit,show 2*t<120976 by omega]

theorem orBit (u v t : Nat) : atTick (u ||| v) t=(atTick u t || atTick v t) :=
  by rw [atTick,Nat.testBit_or];rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Collision
