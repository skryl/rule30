import Rule30.ComplexityWindowRange3

/-! Check all predecessor choices, including both finite endpoint ranks. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

namespace Field.Lift.Window.Proof

private theorem back1152 : Batch 1152 32 := ⟨by decide +kernel⟩
private theorem back1184 : Batch 1184 32 := ⟨by decide +kernel⟩
private theorem back1216 : Batch 1216 32 := ⟨by decide +kernel⟩
private theorem back1248 : Batch 1248 32 := ⟨by decide +kernel⟩
private theorem back1280 : Batch 1280 32 := ⟨by decide +kernel⟩
private theorem back1312 : Batch 1312 32 := ⟨by decide +kernel⟩
private theorem back1344 : Batch 1344 32 := ⟨by decide +kernel⟩
private theorem back1376 : Batch 1376 32 := ⟨by decide +kernel⟩
private theorem back1408 : Batch 1408 32 := ⟨by decide +kernel⟩
private theorem back1440 : Batch 1440 32 := ⟨by decide +kernel⟩
private theorem back1472 : Batch 1472 32 := ⟨by decide +kernel⟩
private theorem back1504 : Batch 1504 32 := ⟨by decide +kernel⟩

theorem section4 : Batch 1152 384 :=
  (glue (glue (glue back1152 (glue back1184 back1216))
      (glue back1248 (glue back1280 back1312)))
    (glue (glue back1344 (glue back1376 back1408))
      (glue back1440 (glue back1472 back1504))))

end Field.Lift.Window.Proof
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
