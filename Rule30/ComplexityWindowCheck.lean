import Rule30.ComplexityWindowData

/-! Exhaustive checks of the finite path certificate. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

namespace Field.Lift.Window.Proof

private theorem initial0 : verify initialAt 0 100 = true := by decide +kernel
private theorem initial100 : verify initialAt 100 100 = true := by decide +kernel
private theorem initial200 : verify initialAt 200 100 = true := by decide +kernel
private theorem initial300 : verify initialAt 300 100 = true := by decide +kernel
private theorem initial400 : verify initialAt 400 100 = true := by decide +kernel
private theorem initial500 : verify initialAt 500 100 = true := by decide +kernel
private theorem initial600 : verify initialAt 600 100 = true := by decide +kernel
private theorem initial700 : verify initialAt 700 58 = true := by decide +kernel

theorem allInitial : verify initialAt 0 758 = true :=
  (together (together (together initial0 initial100) (together initial200 initial300)) (together (together initial400 initial500) (together initial600 initial700)))

private theorem legal0 : verify legalAt 0 40 = true := by decide +kernel
private theorem legal40 : verify legalAt 40 40 = true := by decide +kernel
private theorem legal80 : verify legalAt 80 40 = true := by decide +kernel
private theorem legal120 : verify legalAt 120 40 = true := by decide +kernel
private theorem legal160 : verify legalAt 160 40 = true := by decide +kernel
private theorem legal200 : verify legalAt 200 40 = true := by decide +kernel
private theorem legal240 : verify legalAt 240 40 = true := by decide +kernel
private theorem legal280 : verify legalAt 280 40 = true := by decide +kernel
private theorem legal320 : verify legalAt 320 40 = true := by decide +kernel
private theorem legal360 : verify legalAt 360 40 = true := by decide +kernel
private theorem legal400 : verify legalAt 400 40 = true := by decide +kernel
private theorem legal440 : verify legalAt 440 40 = true := by decide +kernel
private theorem legal480 : verify legalAt 480 40 = true := by decide +kernel
private theorem legal520 : verify legalAt 520 40 = true := by decide +kernel
private theorem legal560 : verify legalAt 560 40 = true := by decide +kernel
private theorem legal600 : verify legalAt 600 40 = true := by decide +kernel
private theorem legal640 : verify legalAt 640 40 = true := by decide +kernel
private theorem legal680 : verify legalAt 680 40 = true := by decide +kernel
private theorem legal720 : verify legalAt 720 38 = true := by decide +kernel

theorem allLegal : verify legalAt 0 758 = true :=
  (together (together (together (together legal0 legal40) (together legal80 legal120)) (together (together legal160 legal200) (together legal240 (together legal280 legal320)))) (together (together (together legal360 legal400) (together legal440 (together legal480 legal520))) (together (together legal560 legal600) (together legal640 (together legal680 legal720)))))

private theorem front0 : verify frontAt 0 42 = true := by decide +kernel
private theorem front42 : verify frontAt 42 42 = true := by decide +kernel
private theorem front84 : verify frontAt 84 42 = true := by decide +kernel
private theorem front126 : verify frontAt 126 42 = true := by decide +kernel

theorem allFront : verify frontAt 0 168 = true :=
  (together (together front0 front42) (together front84 front126))

theorem arrival : Data.start data.back=true := by decide +kernel
theorem launch : Data.start data.front=true := by decide +kernel

end Field.Lift.Window.Proof
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
