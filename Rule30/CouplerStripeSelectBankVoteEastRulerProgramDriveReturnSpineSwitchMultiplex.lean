import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMemory

/-! A second selectable write. The three downstream bits
are the current contents of three more rays. Both the
initial contents and their later updates are allowed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000


def push (n : Nat) (b : Bool) := 2*n + b.toNat

def long (a g z u v w : Bool) :=
  push (push (push (lower false false a true false g z) u) v) w

def writeAt (a : Bool) : Nat := if a then 348 else 788
def readAt (a : Bool) : Nat := if a then 1068 else 1352
def decoder (a g z u v : Bool) := (if a then g ^^ z else true) ^^ select g u v

theorem computedWrite (a g z u v w : Bool) :
    let k := walk (long a g z u v w) (writeAt a)
    k.testBit 2=(u ^^ g) ∧ k.testBit 1=(v ^^ !g) := by
  cases a <;> cases g <;> cases z <;> decide +revert +kernel

theorem computedRead (a g z u v : Bool) :
    let k := walk (long a g z u v false) (readAt a)
    k.testBit 0=(decoder a g z u v) := by
  cases a <;> cases g <;> cases z <;> decide +revert +kernel

theorem downstream (a g z u v w : Bool) :
    let k := walk (long a g z u v w) (readAt a)
    k.testBit 0=(w ^^ decoder a g z u v) := by
  cases w
  · simp only [Bool.false_xor]
    exact computedRead a g z u v
  have e : long a g z u v true=(long a g z u v false ^^^ 1) := by
    decide +revert +kernel
  dsimp only
  rw [e,lowXor,Nat.testBit_xor,computedRead]
  exact (show ∀b : Bool,(b ^^ true)=(true ^^ b) by decide) _

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
