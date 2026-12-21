import Rule30.ComplexityWindowRange4

/-! Check all predecessor choices, including both finite endpoint ranks. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

namespace Field.Lift.Window.Proof

private theorem back1536 : Batch 1536 32 := ⟨by decide +kernel⟩
private theorem back1568 : Batch 1568 32 := ⟨by decide +kernel⟩
private theorem back1600 : Batch 1600 32 := ⟨by decide +kernel⟩
private theorem back1632 : Batch 1632 32 := ⟨by decide +kernel⟩
private theorem back1664 : Batch 1664 32 := ⟨by decide +kernel⟩
private theorem back1696 : Batch 1696 32 := ⟨by decide +kernel⟩
private theorem back1728 : Batch 1728 32 := ⟨by decide +kernel⟩
private theorem back1760 : Batch 1760 32 := ⟨by decide +kernel⟩
private theorem back1792 : Batch 1792 32 := ⟨by decide +kernel⟩
private theorem back1824 : Batch 1824 32 := ⟨by decide +kernel⟩
private theorem back1856 : Batch 1856 32 := ⟨by decide +kernel⟩
private theorem back1888 : Batch 1888 32 := ⟨by decide +kernel⟩

theorem section5 : Batch 1536 384 :=
  (glue (glue (glue back1536 (glue back1568 back1600))
      (glue back1632 (glue back1664 back1696)))
    (glue (glue back1728 (glue back1760 back1792))
      (glue back1824 (glue back1856 back1888))))

end Field.Lift.Window.Proof
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
