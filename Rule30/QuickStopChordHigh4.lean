import Rule30.QuickStopChordHigh3

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 44 through 51 on the 67-report board. -/
private theorem stepHigh44 : ∀i : Fin 4, OK true (44+i.val)=true := by
  decide +kernel

private theorem stepHigh48 : ∀i : Fin 4, OK true (48+i.val)=true := by
  decide +kernel

theorem checkHigh4 (i : Nat) (left : 44≤i) (right : i<52) :
    OK true i=true := by
  by_cases h44 : i<48
  · have h := stepHigh44 ⟨i-44,by omega⟩
    simpa only [show 44+(i-44)=i by omega] using h
  by_cases h48 : i<52
  · have h := stepHigh48 ⟨i-48,by omega⟩
    simpa only [show 48+(i-48)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
