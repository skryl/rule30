import Rule30.ForwardSwitchEchoC

namespace Rule30.ForwardSwitch

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

theorem echo24 : ∀ a, EchoCorrect 24 a := by unfold EchoCorrect; decide +kernel
theorem echo25 : ∀ a, EchoCorrect 25 a := by unfold EchoCorrect; decide +kernel
theorem echo26 : ∀ a, EchoCorrect 26 a := by unfold EchoCorrect; decide +kernel
theorem echo27 : ∀ a, EchoCorrect 27 a := by unfold EchoCorrect; decide +kernel
theorem echo28 : ∀ a, EchoCorrect 28 a := by unfold EchoCorrect; decide +kernel
theorem echo29 : ∀ a, EchoCorrect 29 a := by unfold EchoCorrect; decide +kernel
theorem echo30 : ∀ a, EchoCorrect 30 a := by unfold EchoCorrect; decide +kernel
theorem echo31 : ∀ a, EchoCorrect 31 a := by unfold EchoCorrect; decide +kernel

theorem valid_echo (p : Fin 32) (a : Bool) : EchoCorrect p a := by
  match p with
  | ⟨0,_⟩ => exact echo0 a
  | ⟨1,_⟩ => exact echo1 a
  | ⟨2,_⟩ => exact echo2 a
  | ⟨3,_⟩ => exact echo3 a
  | ⟨4,_⟩ => exact echo4 a
  | ⟨5,_⟩ => exact echo5 a
  | ⟨6,_⟩ => exact echo6 a
  | ⟨7,_⟩ => exact echo7 a
  | ⟨8,_⟩ => exact echo8 a
  | ⟨9,_⟩ => exact echo9 a
  | ⟨10,_⟩ => exact echo10 a
  | ⟨11,_⟩ => exact echo11 a
  | ⟨12,_⟩ => exact echo12 a
  | ⟨13,_⟩ => exact echo13 a
  | ⟨14,_⟩ => exact echo14 a
  | ⟨15,_⟩ => exact echo15 a
  | ⟨16,_⟩ => exact echo16 a
  | ⟨17,_⟩ => exact echo17 a
  | ⟨18,_⟩ => exact echo18 a
  | ⟨19,_⟩ => exact echo19 a
  | ⟨20,_⟩ => exact echo20 a
  | ⟨21,_⟩ => exact echo21 a
  | ⟨22,_⟩ => exact echo22 a
  | ⟨23,_⟩ => exact echo23 a
  | ⟨24,_⟩ => exact echo24 a
  | ⟨25,_⟩ => exact echo25 a
  | ⟨26,_⟩ => exact echo26 a
  | ⟨27,_⟩ => exact echo27 a
  | ⟨28,_⟩ => exact echo28 a
  | ⟨29,_⟩ => exact echo29 a
  | ⟨30,_⟩ => exact echo30 a
  | ⟨31,_⟩ => exact echo31 a
  | ⟨n+32,_⟩ => omega

end Rule30.ForwardSwitch
