import Rule30.ComplexityWindowRange2

/-! Check all predecessor choices, including both finite endpoint ranks. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

namespace Field.Lift.Window.Proof

private theorem back768 : Batch 768 32 := ⟨by decide +kernel⟩
private theorem back800 : Batch 800 32 := ⟨by decide +kernel⟩
private theorem back832 : Batch 832 32 := ⟨by decide +kernel⟩
private theorem back864 : Batch 864 32 := ⟨by decide +kernel⟩
private theorem back896 : Batch 896 32 := ⟨by decide +kernel⟩
private theorem back928 : Batch 928 32 := ⟨by decide +kernel⟩
private theorem back960 : Batch 960 32 := ⟨by decide +kernel⟩
private theorem back992 : Batch 992 32 := ⟨by decide +kernel⟩
private theorem back1024 : Batch 1024 32 := ⟨by decide +kernel⟩
private theorem back1056 : Batch 1056 32 := ⟨by decide +kernel⟩
private theorem back1088 : Batch 1088 32 := ⟨by decide +kernel⟩
private theorem back1120 : Batch 1120 32 := ⟨by decide +kernel⟩

theorem section3 : Batch 768 384 :=
  (glue (glue (glue back768 (glue back800 back832))
      (glue back864 (glue back896 back928)))
    (glue (glue back960 (glue back992 back1024))
      (glue back1056 (glue back1088 back1120))))

end Field.Lift.Window.Proof
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
