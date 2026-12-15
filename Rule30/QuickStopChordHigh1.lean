import Rule30.QuickStopChordLow7

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 0 through 15 on the 67-report board. -/
private theorem stepHigh0 : ∀i : Fin 4, OK true (0+i.val)=true := by
  decide +kernel

private theorem stepHigh4 : ∀i : Fin 4, OK true (4+i.val)=true := by
  decide +kernel

private theorem stepHigh8 : ∀i : Fin 4, OK true (8+i.val)=true := by
  decide +kernel

private theorem stepHigh12 : ∀i : Fin 4, OK true (12+i.val)=true := by
  decide +kernel

theorem checkHigh1 (i : Nat) (left : 0≤i) (right : i<16) :
    OK true i=true := by
  by_cases h0 : i<4
  · have h := stepHigh0 ⟨i-0,by omega⟩
    simpa only [show 0+(i-0)=i by omega] using h
  by_cases h4 : i<8
  · have h := stepHigh4 ⟨i-4,by omega⟩
    simpa only [show 4+(i-4)=i by omega] using h
  by_cases h8 : i<12
  · have h := stepHigh8 ⟨i-8,by omega⟩
    simpa only [show 8+(i-8)=i by omega] using h
  by_cases h12 : i<16
  · have h := stepHigh12 ⟨i-12,by omega⟩
    simpa only [show 12+(i-12)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
