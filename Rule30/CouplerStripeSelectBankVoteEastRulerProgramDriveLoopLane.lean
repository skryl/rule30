import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDrivePath

/-! In-kernel parallel checking. Each of 256 lanes contains
one controller and two data cells. Right shifts are masked so
that no lane can supply a bit to another. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Loop
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Lane := Fin 256

def slot (i : Lane) (x : Nat) := (x >>> (32*i.val)) % 2^32

def one := (2^(32*256)-1)/(2^32-1)
def mask (k : Nat) := one*(2^k-1)

theorem masks (i : Lane) :
    slot i one=1 ∧ slot i (2*one)=2 ∧ slot i (mask 31)=2^31-1 ∧
    slot i (mask 30)=2^30-1 ∧ slot i (one*(2^32-4))=2^32-4 := by
  decide +revert +kernel

@[simp] theorem slot_zero (i : Lane) : slot i 0=0 := by simp [slot]

@[simp] theorem slot_or (i : Lane) (x y : Nat) : slot i (x ||| y)=slot i x ||| slot i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [slot,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftRight]
  cases decide (j<32) <;> simp

@[simp] theorem slot_and (i : Lane) (x y : Nat) : slot i (x &&& y)=slot i x &&& slot i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [slot,Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_shiftRight]
  cases decide (j<32) <;> simp

@[simp] theorem slot_xor (i : Lane) (x y : Nat) : slot i (x ^^^ y)=slot i x ^^^ slot i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [slot,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_shiftRight]
  cases decide (j<32) <;> simp

theorem shifted (i : Lane) (x k n : Nat) (l : k+n=32)
    (g : slot i (mask n)=2^n-1) :
    slot i ((x >>> k) &&& mask n)=slot i x >>> k := by
  rw [slot_and,g]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [slot,Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases u : j<n
  · rw [decide_eq_true u,decide_eq_true (by omega : j<32),
      decide_eq_true (by omega : k+j<32),show k+(32*i.val+j)=32*i.val+(k+j) by omega]
    simp
  rw [decide_eq_false u,decide_eq_false (by omega : ¬k+j<32)]
  simp

def tick (x : Nat) :=
  x ^^^ (((x >>> 1) &&& mask 31) ||| ((x >>> 2) &&& mask 30))

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => tick (orbit x t)

theorem project (i : Lane) (x t : Nat) :
    slot i (orbit x t)=walk (slot i x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit,tick,slot_xor,slot_or,shifted i _ 1 31 rfl (masks i).2.2.1,
      shifted i _ 2 30 rfl (masks i).2.2.2.1,ih,walk,hop]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Loop
