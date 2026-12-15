import Rule30.QuickStopChordLow5

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 57 through 60 on the 63-report board. -/
private theorem step57 : ∀i : Fin 4, OK false (57+i.val)=true := by
  decide +kernel

theorem checkLow6 (i : Nat) (left : 57≤i) (right : i<61) :
    OK false i=true := by
  by_cases h57 : i<61
  · have h := step57 ⟨i-57,by omega⟩
    simpa only [show 57+(i-57)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
