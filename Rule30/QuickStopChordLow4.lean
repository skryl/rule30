import Rule30.QuickStopChordLow3

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 44 through 51 on the 63-report board. -/
private theorem step44 : ∀i : Fin 4, OK false (44+i.val)=true := by
  decide +kernel

private theorem step48 : ∀i : Fin 4, OK false (48+i.val)=true := by
  decide +kernel

theorem checkLow4 (i : Nat) (left : 44≤i) (right : i<52) :
    OK false i=true := by
  by_cases h44 : i<48
  · have h := step44 ⟨i-44,by omega⟩
    simpa only [show 44+(i-44)=i by omega] using h
  by_cases h48 : i<52
  · have h := step48 ⟨i-48,by omega⟩
    simpa only [show 48+(i-48)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
