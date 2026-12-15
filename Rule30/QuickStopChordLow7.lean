import Rule30.QuickStopChordLow6

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 61 through 62 on the 63-report board. -/
private theorem step61 : ∀i : Fin 2, OK false (61+i.val)=true := by
  decide +kernel

theorem checkLow7 (i : Nat) (left : 61≤i) (right : i<63) :
    OK false i=true := by
  by_cases h61 : i<63
  · have h := step61 ⟨i-61,by omega⟩
    simpa only [show 61+(i-61)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
