import Rule30.QuickStopChordLow4

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 52 through 56 on the 63-report board. -/
private theorem step52 : ∀i : Fin 4, OK false (52+i.val)=true := by
  decide +kernel

private theorem step56 : ∀i : Fin 1, OK false (56+i.val)=true := by
  decide +kernel

theorem checkLow5 (i : Nat) (left : 52≤i) (right : i<57) :
    OK false i=true := by
  by_cases h52 : i<56
  · have h := step52 ⟨i-52,by omega⟩
    simpa only [show 52+(i-52)=i by omega] using h
  by_cases h56 : i<57
  · have h := step56 ⟨i-56,by omega⟩
    simpa only [show 56+(i-56)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
