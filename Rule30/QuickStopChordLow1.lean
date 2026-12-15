import Rule30.QuickStopChordData

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 0 through 15 on the 63-report board. -/
private theorem step0 : ∀i : Fin 4, OK false (0+i.val)=true := by
  decide +kernel

private theorem step4 : ∀i : Fin 4, OK false (4+i.val)=true := by
  decide +kernel

private theorem step8 : ∀i : Fin 4, OK false (8+i.val)=true := by
  decide +kernel

private theorem step12 : ∀i : Fin 4, OK false (12+i.val)=true := by
  decide +kernel

theorem checkLow1 (i : Nat) (left : 0≤i) (right : i<16) :
    OK false i=true := by
  by_cases h0 : i<4
  · have h := step0 ⟨i-0,by omega⟩
    simpa only [show 0+(i-0)=i by omega] using h
  by_cases h4 : i<8
  · have h := step4 ⟨i-4,by omega⟩
    simpa only [show 4+(i-4)=i by omega] using h
  by_cases h8 : i<12
  · have h := step8 ⟨i-8,by omega⟩
    simpa only [show 8+(i-8)=i by omega] using h
  by_cases h12 : i<16
  · have h := step12 ⟨i-12,by omega⟩
    simpa only [show 12+(i-12)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
