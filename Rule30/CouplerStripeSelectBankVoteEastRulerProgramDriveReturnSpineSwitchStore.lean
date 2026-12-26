import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchCode

/-! Two further independent literal bits on the same board.
The 34-site program resets. These two registers need not.
Their update repeats on their current values. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000


def carry (p q a b e : Bool) :=
  (!p && !q && (e == (a && b))) || (p && q && !b)

def cross (p q : Bool) := !p && !q

def bias (p q a b e : Bool) :=
  (!p && !q && !a && !b && e) || (p && q && e)

def lower (p q a b e g z : Bool) :=
  4*code p q a b e + 2*g.toNat + z.toNat

theorem checked (p q a b e g : Bool) :
    walk (lower p q a b e g false) 8192 =
    lower p q a b e (g ^^ carry p q a b e) ((g && cross p q) ^^ bias p q a b e) := by
  cases p <;> cases q <;> cases a <;> cases b <;> cases e <;> decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
