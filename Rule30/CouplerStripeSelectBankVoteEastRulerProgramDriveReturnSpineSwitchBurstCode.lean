import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchCode

/-! Short exact gates on ten consecutive moving cells
below a blank guard. Four successive destinations each
acquire the same controlled bit, then a fifth result
uses a nonlinear condition on the preceding data. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000


def hit (c a b : Bool) := c && (a == b)
def later (c a b d e f : Bool) := hit c a b && (f == (a && (d || e)))

def fire (w : Nat) := hit (w.testBit 9) (w.testBit 8) (w.testBit 7)
def again (w : Nat) :=
  later (w.testBit 9) (w.testBit 8) (w.testBit 7) (w.testBit 6)
    (w.testBit 5) (w.testBit 4)

def Same (w t j : Nat) (b : Bool) :=
  (walk w t >>> j)=((w >>> j) ^^^ b.toNat)

def Good (w : Nat) :=
  Same w 2 6 (fire w) ∧ Same w 4 5 (fire w) ∧
  Same w 8 3 (fire w) ∧ Same w 16 2 (fire w) ∧
  Same w 32 0 (again w) ∧ walk w 64=w

instance (w : Nat) : Decidable (Good w) := by unfold Good Same;infer_instance

theorem verified : ∀i : Fin 1024, Good i.val := by decide +kernel

theorem gate (c a b d e f : Bool) :
    let r := hit c a b
    let d' := d ^^ r
    let e' := e ^^ r
    later c a b d e f=(r && (f == (a && !(d' && e')))) := by
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
