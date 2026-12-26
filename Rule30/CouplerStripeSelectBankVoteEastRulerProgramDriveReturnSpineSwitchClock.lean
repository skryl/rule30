import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchCode

/-! A common return period for the entire 34-cell board,
including both table inputs and the destination. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000

theorem returns (p q a b e : Bool) :
    walk (code p q a b e) 8192=code p q a b e := by
  cases p <;> cases q <;> cases a <;> cases b <;> decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
