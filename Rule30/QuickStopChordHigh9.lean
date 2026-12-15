import Rule30.QuickStopChordHigh8

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 66 through 66 on the 67-report board. -/
private theorem stepHigh66 : ∀i : Fin 1, OK true (66+i.val)=true := by
  decide +kernel

theorem checkHigh9 (i : Nat) (left : 66≤i) (right : i<67) :
    OK true i=true := by
  by_cases h66 : i<67
  · have h := stepHigh66 ⟨i-66,by omega⟩
    simpa only [show 66+(i-66)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
