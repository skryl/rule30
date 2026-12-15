import Rule30.QuickStopChordHigh5

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 57 through 59 on the 67-report board. -/
private theorem stepHigh57 : ∀i : Fin 3, OK true (57+i.val)=true := by
  decide +kernel

theorem checkHigh6 (i : Nat) (left : 57≤i) (right : i<60) :
    OK true i=true := by
  by_cases h57 : i<60
  · have h := stepHigh57 ⟨i-57,by omega⟩
    simpa only [show 57+(i-57)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
