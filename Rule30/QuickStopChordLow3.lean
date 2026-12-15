import Rule30.QuickStopChordLow2

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 32 through 43 on the 63-report board. -/
private theorem step32 : ∀i : Fin 4, OK false (32+i.val)=true := by
  decide +kernel

private theorem step36 : ∀i : Fin 4, OK false (36+i.val)=true := by
  decide +kernel

private theorem step40 : ∀i : Fin 4, OK false (40+i.val)=true := by
  decide +kernel

theorem checkLow3 (i : Nat) (left : 32≤i) (right : i<44) :
    OK false i=true := by
  by_cases h32 : i<36
  · have h := step32 ⟨i-32,by omega⟩
    simpa only [show 32+(i-32)=i by omega] using h
  by_cases h36 : i<40
  · have h := step36 ⟨i-36,by omega⟩
    simpa only [show 36+(i-36)=i by omega] using h
  by_cases h40 : i<44
  · have h := step40 ⟨i-40,by omega⟩
    simpa only [show 40+(i-40)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
