import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalSearch

/-! The kernel verifies all three candidate strips by replaying
their full packed prefixes and checking the coverage masks. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
set_option Elab.async false
set_option maxHeartbeats 500000000
set_option maxRecDepth 20000

def early : Nat := strip_candidate% 0

theorem earlyCheck : strip early 482609 527724=true := by decide +kernel

def middle : Nat := strip_candidate% 1

theorem middleCheck : strip middle 603583 634886=true := by decide +kernel

def late : Nat := strip_candidate% 2

theorem lateCheck : strip late 603583 645655=true := by decide +kernel

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal
