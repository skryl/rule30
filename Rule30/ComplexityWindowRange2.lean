import Rule30.ComplexityWindowRange1

/-! Check all predecessor choices, including both finite endpoint ranks. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

namespace Field.Lift.Window.Proof

private theorem back384 : Batch 384 32 := ⟨by decide +kernel⟩
private theorem back416 : Batch 416 32 := ⟨by decide +kernel⟩
private theorem back448 : Batch 448 32 := ⟨by decide +kernel⟩
private theorem back480 : Batch 480 32 := ⟨by decide +kernel⟩
private theorem back512 : Batch 512 32 := ⟨by decide +kernel⟩
private theorem back544 : Batch 544 32 := ⟨by decide +kernel⟩
private theorem back576 : Batch 576 32 := ⟨by decide +kernel⟩
private theorem back608 : Batch 608 32 := ⟨by decide +kernel⟩
private theorem back640 : Batch 640 32 := ⟨by decide +kernel⟩
private theorem back672 : Batch 672 32 := ⟨by decide +kernel⟩
private theorem back704 : Batch 704 32 := ⟨by decide +kernel⟩
private theorem back736 : Batch 736 32 := ⟨by decide +kernel⟩

theorem section2 : Batch 384 384 :=
  (glue (glue (glue back384 (glue back416 back448))
      (glue back480 (glue back512 back544)))
    (glue (glue back576 (glue back608 back640))
      (glue back672 (glue back704 back736))))

end Field.Lift.Window.Proof
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
