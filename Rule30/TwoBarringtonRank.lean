import Rule30.FiveFormula

/-! Count binary levels. In particular an OR expressed by De Morgan
costs the same single level as an AND. -/
namespace Rule30.Two.Barrington
open Pulse.Five (Formula)
variable {α : Type}

def rank : Formula α → Nat
  | .zero | .atom _ => 0
  | .neg f => rank f
  | .both f g => max (rank f) (rank g)+1

theorem rank_le (f : Formula α) : rank f≤f.depth := by
  induction f <;> simp [rank,Formula.depth] <;> omega

end Rule30.Two.Barrington
