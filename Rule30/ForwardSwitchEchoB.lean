import Rule30.ForwardSwitchEchoA

namespace Rule30.ForwardSwitch

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

theorem echo8 : ∀ a, EchoCorrect 8 a := by unfold EchoCorrect; decide +kernel
theorem echo9 : ∀ a, EchoCorrect 9 a := by unfold EchoCorrect; decide +kernel
theorem echo10 : ∀ a, EchoCorrect 10 a := by unfold EchoCorrect; decide +kernel
theorem echo11 : ∀ a, EchoCorrect 11 a := by unfold EchoCorrect; decide +kernel
theorem echo12 : ∀ a, EchoCorrect 12 a := by unfold EchoCorrect; decide +kernel
theorem echo13 : ∀ a, EchoCorrect 13 a := by unfold EchoCorrect; decide +kernel
theorem echo14 : ∀ a, EchoCorrect 14 a := by unfold EchoCorrect; decide +kernel
theorem echo15 : ∀ a, EchoCorrect 15 a := by unfold EchoCorrect; decide +kernel

end Rule30.ForwardSwitch
