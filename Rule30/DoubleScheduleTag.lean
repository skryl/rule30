import Rule30.DoublePortState

/-! Both test results in one two-bit value. -/
namespace Rule30.Double.State

/-- Active-high bits for the B and C zero tests, respectively. -/
def tag (s : State) : Nat :=
  (if s.b=0 then 1 else 0) + (if s.c=0 then 2 else 0)

theorem tag_lt_four (s : State) : s.tag < 4 := by
  unfold tag
  split <;> split <;> decide

theorem tag_eq_zero (s : State) : s.tag=0 ↔ s.b≠0 ∧ s.c≠0 := by
  by_cases b : s.b=0 <;> by_cases c : s.c=0 <;> simp [tag,b,c]

theorem tag_b (s : State) : s.tag%2=1 ↔ s.b=0 := by
  by_cases b : s.b=0 <;> by_cases c : s.c=0 <;> simp [tag,b,c]

theorem tag_c (s : State) : 2 ≤ s.tag ↔ s.c=0 := by
  by_cases b : s.b=0 <;> by_cases c : s.c=0 <;> simp [tag,b,c]

theorem tag_three (s : State) : s.tag=3 ↔ s.b=0 ∧ s.c=0 := by
  by_cases b : s.b=0 <;> by_cases c : s.c=0 <;> simp [tag,b,c]

end Rule30.Double.State
