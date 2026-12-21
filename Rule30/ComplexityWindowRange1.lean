import Rule30.ComplexityWindowCheck

/-! Check all predecessor choices, including both finite endpoint ranks. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000

namespace Field.Lift.Window.Proof

/-- The packet keeps type comparison at the level of numeric bounds when
combining checked ranges. -/
structure Batch (j n : Nat) : Prop where
  ok : verify backAt j n=true

theorem glue {j n r : Nat} (h : Batch j n) (p : Batch (j+n) r) : Batch j (n+r) :=
  ⟨together h.ok p.ok⟩


private theorem back0 : Batch 0 32 := ⟨by decide +kernel⟩
private theorem back32 : Batch 32 32 := ⟨by decide +kernel⟩
private theorem back64 : Batch 64 32 := ⟨by decide +kernel⟩
private theorem back96 : Batch 96 32 := ⟨by decide +kernel⟩
private theorem back128 : Batch 128 32 := ⟨by decide +kernel⟩
private theorem back160 : Batch 160 32 := ⟨by decide +kernel⟩
private theorem back192 : Batch 192 32 := ⟨by decide +kernel⟩
private theorem back224 : Batch 224 32 := ⟨by decide +kernel⟩
private theorem back256 : Batch 256 32 := ⟨by decide +kernel⟩
private theorem back288 : Batch 288 32 := ⟨by decide +kernel⟩
private theorem back320 : Batch 320 32 := ⟨by decide +kernel⟩
private theorem back352 : Batch 352 32 := ⟨by decide +kernel⟩

theorem section1 : Batch 0 384 :=
  (glue (glue (glue back0 (glue back32 back64))
      (glue back96 (glue back128 back160)))
    (glue (glue back192 (glue back224 back256))
      (glue back288 (glue back320 back352))))

end Field.Lift.Window.Proof
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
