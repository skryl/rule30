import Rule30.QuickStopChordHigh4

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 52 through 56 on the 67-report board. -/
private theorem stepHigh52 : ∀i : Fin 4, OK true (52+i.val)=true := by
  decide +kernel

private theorem stepHigh56 : ∀i : Fin 1, OK true (56+i.val)=true := by
  decide +kernel

theorem checkHigh5 (i : Nat) (left : 52≤i) (right : i<57) :
    OK true i=true := by
  by_cases h52 : i<56
  · have h := stepHigh52 ⟨i-52,by omega⟩
    simpa only [show 52+(i-52)=i by omega] using h
  by_cases h56 : i<57
  · have h := stepHigh56 ⟨i-56,by omega⟩
    simpa only [show 56+(i-56)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
