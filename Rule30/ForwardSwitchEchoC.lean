import Rule30.ForwardSwitchEchoB

namespace Rule30.ForwardSwitch

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

theorem echo16 : ∀ a, EchoCorrect 16 a := by unfold EchoCorrect; decide +kernel
theorem echo17 : ∀ a, EchoCorrect 17 a := by unfold EchoCorrect; decide +kernel
theorem echo18 : ∀ a, EchoCorrect 18 a := by unfold EchoCorrect; decide +kernel
theorem echo19 : ∀ a, EchoCorrect 19 a := by unfold EchoCorrect; decide +kernel
theorem echo20 : ∀ a, EchoCorrect 20 a := by unfold EchoCorrect; decide +kernel
theorem echo21 : ∀ a, EchoCorrect 21 a := by unfold EchoCorrect; decide +kernel
theorem echo22 : ∀ a, EchoCorrect 22 a := by unfold EchoCorrect; decide +kernel
theorem echo23 : ∀ a, EchoCorrect 23 a := by unfold EchoCorrect; decide +kernel

end Rule30.ForwardSwitch
