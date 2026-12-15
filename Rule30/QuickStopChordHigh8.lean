import Rule30.QuickStopChordHigh7

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 63 through 65 on the 67-report board. -/
private theorem stepHigh63 : ∀i : Fin 3, OK true (63+i.val)=true := by
  decide +kernel

theorem checkHigh8 (i : Nat) (left : 63≤i) (right : i<66) :
    OK true i=true := by
  by_cases h63 : i<66
  · have h := stepHigh63 ⟨i-63,by omega⟩
    simpa only [show 63+(i-63)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
