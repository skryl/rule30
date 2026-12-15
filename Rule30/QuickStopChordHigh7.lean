import Rule30.QuickStopChordHigh6

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 60 through 62 on the 67-report board. -/
private theorem stepHigh60 : ∀i : Fin 3, OK true (60+i.val)=true := by
  decide +kernel

theorem checkHigh7 (i : Nat) (left : 60≤i) (right : i<63) :
    OK true i=true := by
  by_cases h60 : i<63
  · have h := stepHigh60 ⟨i-60,by omega⟩
    simpa only [show 60+(i-60)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
