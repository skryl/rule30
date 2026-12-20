import Rule30.LampStopQuintWakeAct

/-! Kernel reductions for all sixteen command plates and all four input rows. -/
namespace Rule30.LampStop.Quint.Wake.Act
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 22000

def valid (g : Op) := ∀ b c : Bool, travel (span b (eval g b c)) (mark b (eval g b c)) 16
    252 (data g b c)=true

private theorem op0 : valid 0 := by unfold valid;decide +kernel
private theorem op1 : valid 1 := by unfold valid;decide +kernel
private theorem op2 : valid 2 := by unfold valid;decide +kernel
private theorem op3 : valid 3 := by unfold valid;decide +kernel
private theorem op4 : valid 4 := by unfold valid;decide +kernel
private theorem op5 : valid 5 := by unfold valid;decide +kernel
private theorem op6 : valid 6 := by unfold valid;decide +kernel
private theorem op7 : valid 7 := by unfold valid;decide +kernel
private theorem op8 : valid 8 := by unfold valid;decide +kernel
private theorem op9 : valid 9 := by unfold valid;decide +kernel
private theorem op10 : valid 10 := by unfold valid;decide +kernel
private theorem op11 : valid 11 := by unfold valid;decide +kernel
private theorem op12 : valid 12 := by unfold valid;decide +kernel
private theorem op13 : valid 13 := by unfold valid;decide +kernel
private theorem op14 : valid 14 := by unfold valid;decide +kernel
private theorem op15 : valid 15 := by unfold valid;decide +kernel

theorem table (g : Op) : valid g := by
  obtain ⟨n,h⟩ := g
  match n,h with
  | 0,_ => exact op0
  | 1,_ => exact op1
  | 2,_ => exact op2
  | 3,_ => exact op3
  | 4,_ => exact op4
  | 5,_ => exact op5
  | 6,_ => exact op6
  | 7,_ => exact op7
  | 8,_ => exact op8
  | 9,_ => exact op9
  | 10,_ => exact op10
  | 11,_ => exact op11
  | 12,_ => exact op12
  | 13,_ => exact op13
  | 14,_ => exact op14
  | 15,_ => exact op15
  | _+16,_ => omega

end Rule30.LampStop.Quint.Wake.Act
