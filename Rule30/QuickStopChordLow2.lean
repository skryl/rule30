import Rule30.QuickStopChordLow1

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

/-! Verification of slots 16 through 31 on the 63-report board. -/
private theorem step16 : ∀i : Fin 4, OK false (16+i.val)=true := by
  decide +kernel

private theorem step20 : ∀i : Fin 4, OK false (20+i.val)=true := by
  decide +kernel

private theorem step24 : ∀i : Fin 4, OK false (24+i.val)=true := by
  decide +kernel

private theorem step28 : ∀i : Fin 4, OK false (28+i.val)=true := by
  decide +kernel

theorem checkLow2 (i : Nat) (left : 16≤i) (right : i<32) :
    OK false i=true := by
  by_cases h16 : i<20
  · have h := step16 ⟨i-16,by omega⟩
    simpa only [show 16+(i-16)=i by omega] using h
  by_cases h20 : i<24
  · have h := step20 ⟨i-20,by omega⟩
    simpa only [show 20+(i-20)=i by omega] using h
  by_cases h24 : i<28
  · have h := step24 ⟨i-24,by omega⟩
    simpa only [show 24+(i-24)=i by omega] using h
  by_cases h28 : i<32
  · have h := step28 ⟨i-28,by omega⟩
    simpa only [show 28+(i-28)=i by omega] using h
  omega

end Rule30.Quick.Stop.Free.Port.Chord
