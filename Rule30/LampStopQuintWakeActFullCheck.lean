import Rule30.LampStopQuintWakeActFullData

/-! Check each 6,840-tick transient independently in the kernel. -/
namespace Rule30.LampStop.Quint.Wake.Act.Full
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

private theorem op0_false_false : valid 0 false false=true := by decide +kernel
private theorem op0_false_true : valid 0 false true=true := by decide +kernel
private theorem op0_true_false : valid 0 true false=true := by decide +kernel
private theorem op0_true_true : valid 0 true true=true := by decide +kernel

private theorem op1_false_false : valid 1 false false=true := by decide +kernel
private theorem op1_false_true : valid 1 false true=true := by decide +kernel
private theorem op1_true_false : valid 1 true false=true := by decide +kernel
private theorem op1_true_true : valid 1 true true=true := by decide +kernel

private theorem op2_false_false : valid 2 false false=true := by decide +kernel
private theorem op2_false_true : valid 2 false true=true := by decide +kernel
private theorem op2_true_false : valid 2 true false=true := by decide +kernel
private theorem op2_true_true : valid 2 true true=true := by decide +kernel

private theorem op3_false_false : valid 3 false false=true := by decide +kernel
private theorem op3_false_true : valid 3 false true=true := by decide +kernel
private theorem op3_true_false : valid 3 true false=true := by decide +kernel
private theorem op3_true_true : valid 3 true true=true := by decide +kernel

private theorem op4_false_false : valid 4 false false=true := by decide +kernel
private theorem op4_false_true : valid 4 false true=true := by decide +kernel
private theorem op4_true_false : valid 4 true false=true := by decide +kernel
private theorem op4_true_true : valid 4 true true=true := by decide +kernel

private theorem op5_false_false : valid 5 false false=true := by decide +kernel
private theorem op5_false_true : valid 5 false true=true := by decide +kernel
private theorem op5_true_false : valid 5 true false=true := by decide +kernel
private theorem op5_true_true : valid 5 true true=true := by decide +kernel

private theorem op6_false_false : valid 6 false false=true := by decide +kernel
private theorem op6_false_true : valid 6 false true=true := by decide +kernel
private theorem op6_true_false : valid 6 true false=true := by decide +kernel
private theorem op6_true_true : valid 6 true true=true := by decide +kernel

private theorem op7_false_false : valid 7 false false=true := by decide +kernel
private theorem op7_false_true : valid 7 false true=true := by decide +kernel
private theorem op7_true_false : valid 7 true false=true := by decide +kernel
private theorem op7_true_true : valid 7 true true=true := by decide +kernel

private theorem op8_false_false : valid 8 false false=true := by decide +kernel
private theorem op8_false_true : valid 8 false true=true := by decide +kernel
private theorem op8_true_false : valid 8 true false=true := by decide +kernel
private theorem op8_true_true : valid 8 true true=true := by decide +kernel

private theorem op9_false_false : valid 9 false false=true := by decide +kernel
private theorem op9_false_true : valid 9 false true=true := by decide +kernel
private theorem op9_true_false : valid 9 true false=true := by decide +kernel
private theorem op9_true_true : valid 9 true true=true := by decide +kernel

private theorem op10_false_false : valid 10 false false=true := by decide +kernel
private theorem op10_false_true : valid 10 false true=true := by decide +kernel
private theorem op10_true_false : valid 10 true false=true := by decide +kernel
private theorem op10_true_true : valid 10 true true=true := by decide +kernel

private theorem op11_false_false : valid 11 false false=true := by decide +kernel
private theorem op11_false_true : valid 11 false true=true := by decide +kernel
private theorem op11_true_false : valid 11 true false=true := by decide +kernel
private theorem op11_true_true : valid 11 true true=true := by decide +kernel

private theorem op12_false_false : valid 12 false false=true := by decide +kernel
private theorem op12_false_true : valid 12 false true=true := by decide +kernel
private theorem op12_true_false : valid 12 true false=true := by decide +kernel
private theorem op12_true_true : valid 12 true true=true := by decide +kernel

private theorem op13_false_false : valid 13 false false=true := by decide +kernel
private theorem op13_false_true : valid 13 false true=true := by decide +kernel
private theorem op13_true_false : valid 13 true false=true := by decide +kernel
private theorem op13_true_true : valid 13 true true=true := by decide +kernel

private theorem op14_false_false : valid 14 false false=true := by decide +kernel
private theorem op14_false_true : valid 14 false true=true := by decide +kernel
private theorem op14_true_false : valid 14 true false=true := by decide +kernel
private theorem op14_true_true : valid 14 true true=true := by decide +kernel

private theorem op15_false_false : valid 15 false false=true := by decide +kernel
private theorem op15_false_true : valid 15 false true=true := by decide +kernel
private theorem op15_true_false : valid 15 true false=true := by decide +kernel
private theorem op15_true_true : valid 15 true true=true := by decide +kernel

theorem table (g : Op) (b c : Bool) : valid g b c=true := by
  obtain ⟨n,h⟩ := g
  match n,h,b,c with
  | 0,_,false,false => exact op0_false_false
  | 0,_,false,true => exact op0_false_true
  | 0,_,true,false => exact op0_true_false
  | 0,_,true,true => exact op0_true_true
  | 1,_,false,false => exact op1_false_false
  | 1,_,false,true => exact op1_false_true
  | 1,_,true,false => exact op1_true_false
  | 1,_,true,true => exact op1_true_true
  | 2,_,false,false => exact op2_false_false
  | 2,_,false,true => exact op2_false_true
  | 2,_,true,false => exact op2_true_false
  | 2,_,true,true => exact op2_true_true
  | 3,_,false,false => exact op3_false_false
  | 3,_,false,true => exact op3_false_true
  | 3,_,true,false => exact op3_true_false
  | 3,_,true,true => exact op3_true_true
  | 4,_,false,false => exact op4_false_false
  | 4,_,false,true => exact op4_false_true
  | 4,_,true,false => exact op4_true_false
  | 4,_,true,true => exact op4_true_true
  | 5,_,false,false => exact op5_false_false
  | 5,_,false,true => exact op5_false_true
  | 5,_,true,false => exact op5_true_false
  | 5,_,true,true => exact op5_true_true
  | 6,_,false,false => exact op6_false_false
  | 6,_,false,true => exact op6_false_true
  | 6,_,true,false => exact op6_true_false
  | 6,_,true,true => exact op6_true_true
  | 7,_,false,false => exact op7_false_false
  | 7,_,false,true => exact op7_false_true
  | 7,_,true,false => exact op7_true_false
  | 7,_,true,true => exact op7_true_true
  | 8,_,false,false => exact op8_false_false
  | 8,_,false,true => exact op8_false_true
  | 8,_,true,false => exact op8_true_false
  | 8,_,true,true => exact op8_true_true
  | 9,_,false,false => exact op9_false_false
  | 9,_,false,true => exact op9_false_true
  | 9,_,true,false => exact op9_true_false
  | 9,_,true,true => exact op9_true_true
  | 10,_,false,false => exact op10_false_false
  | 10,_,false,true => exact op10_false_true
  | 10,_,true,false => exact op10_true_false
  | 10,_,true,true => exact op10_true_true
  | 11,_,false,false => exact op11_false_false
  | 11,_,false,true => exact op11_false_true
  | 11,_,true,false => exact op11_true_false
  | 11,_,true,true => exact op11_true_true
  | 12,_,false,false => exact op12_false_false
  | 12,_,false,true => exact op12_false_true
  | 12,_,true,false => exact op12_true_false
  | 12,_,true,true => exact op12_true_true
  | 13,_,false,false => exact op13_false_false
  | 13,_,false,true => exact op13_false_true
  | 13,_,true,false => exact op13_true_false
  | 13,_,true,true => exact op13_true_true
  | 14,_,false,false => exact op14_false_false
  | 14,_,false,true => exact op14_false_true
  | 14,_,true,false => exact op14_true_false
  | 14,_,true,true => exact op14_true_true
  | 15,_,false,false => exact op15_false_false
  | 15,_,false,true => exact op15_false_true
  | 15,_,true,false => exact op15_true_false
  | 15,_,true,true => exact op15_true_true
  | _+16,_,_,_ => omega

end Rule30.LampStop.Quint.Wake.Act.Full
