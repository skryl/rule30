import Rule30.LampHopPlan

/-!
One two-bit numeral specifies the complete initial positive
word for all three trips. Only sites one and two are initially high.
The largest test runs to the gate following tick 14,769.
-/
namespace Rule30.Quick.LampHop
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 12000

def first : Trip := ⟨9,48,277,true,true⟩
def second : Trip := ⟨277,389,2289,true,true⟩
def third : Trip := ⟨2289,2288,14769,true,false⟩

theorem one : first.Good 3 := by decide +kernel
theorem two : second.Good 3 := by decide +kernel
theorem realThird : third.Real 3 := by decide +kernel

private theorem a : third.Case 3 false false := by decide +kernel
private theorem b : third.Case 3 false true := by decide +kernel
private theorem c : third.Case 3 true false := by decide +kernel
private theorem d : third.Case 3 true true := by decide +kernel

theorem three : third.Good 3 := by
  refine ⟨realThird,?_⟩
  intro x y
  cases x <;> cases y
  · exact a
  · exact b
  · exact c
  exact d

end Rule30.Quick.LampHop
