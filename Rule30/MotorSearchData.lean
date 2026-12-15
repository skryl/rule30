import Rule30.MotorSearchTable

/-! Full resets all the way to each reached pair. Prefix reasoning
permits every finite suffix. The kernel checks the finite cases. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search

set_option exponentiation.threshold 2200
set_option maxRecDepth 8000

private theorem data7 (a : Pair) : view (boot a blank blank 0) 7=some (template 0 a) := by
  obtain ⟨l,r⟩ := a
  cases l <;> cases r <;> decide +kernel

set_option maxHeartbeats 5000000 in
private theorem data44 (b c : Pair) :
    view (boot blank b c 0) 44=some (template 1 b) := by
  obtain ⟨l,r⟩ := b
  obtain ⟨v,w⟩ := c
  cases l <;> cases r <;> cases v <;> cases w <;> decide +kernel

set_option maxHeartbeats 5000000 in
private theorem data83 (c : Pair) : view (boot blank blank c 0) 83=some (template 2 c) := by
  obtain ⟨l,r⟩ := c
  cases l <;> cases r <;> decide +kernel

theorem at7 (a b c : Pair) (u : Nat) :
    runs (boot a b c u) 7 ∧ state (boot a b c u) 7%2^125=template 0 a :=
  transfer (first_low a b c u) (data7 a)

theorem at44 (b c : Pair) (u : Nat) :
    runs (boot blank b c u) 44 ∧ state (boot blank b c u) 44%2^125=template 1 b :=
  transfer (Triple.low _ (by decide) (boot_low blank b c u)) (data44 b c)

theorem at83 (c : Pair) (u : Nat) :
    runs (boot blank blank c u) 83 ∧ state (boot blank blank c u) 83%2^125=template 2 c :=
  transfer (Triple.low _ (by decide) (boot_low blank blank c u)) (data83 c)

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Search
