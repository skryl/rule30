import Rule30.QuickStopChordHigh1

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 16 through 31 on the 67-report board. -/
private theorem stepHigh16 : ∀i : Fin 4, OK true (16+i.val)=true := by
  decide +kernel

private theorem stepHigh20 : ∀i : Fin 4, OK true (20+i.val)=true := by
  decide +kernel

private theorem stepHigh24 : ∀i : Fin 4, OK true (24+i.val)=true := by
  decide +kernel

private theorem stepHigh28 : ∀i : Fin 4, OK true (28+i.val)=true := by
  decide +kernel

theorem checkHigh2 (i : Nat) (left : 16≤i) (right : i<32) :
    OK true i=true := by
  by_cases h16 : i<20
  · have h := stepHigh16 ⟨i-16,by omega⟩
    simpa only [show 16+(i-16)=i by omega] using h
  by_cases h20 : i<24
  · have h := stepHigh20 ⟨i-20,by omega⟩
    simpa only [show 20+(i-20)=i by omega] using h
  by_cases h24 : i<28
  · have h := stepHigh24 ⟨i-24,by omega⟩
    simpa only [show 24+(i-24)=i by omega] using h
  by_cases h28 : i<32
  · have h := stepHigh28 ⟨i-28,by omega⟩
    simpa only [show 28+(i-28)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
