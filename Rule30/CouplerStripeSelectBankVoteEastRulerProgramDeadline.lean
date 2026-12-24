import Rule30.CouplerStripeSelectBankVoteEastRulerProgramWindow

/-! The whole programmed prefix and all selected
decisions, including the next handoff after each guard, are
in the past at the receiver tick. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

variable {x : Row} {n s w m k i : Nat} {q : Nat → Point}

theorem due (a : Ready x n s w q) (m : Nat) (e : k≤indexOf n (q w)+2) :
    date x n (s*m) k<s*(m+1) := by
  let d := bound n (q w)
  have l : 48+k≤d := by unfold d bound;omega
  have v := lag x n (s*m) l
  have y : d^2<s := a.budget
  have b := Nat.mul_le_mul_right d (show k≤d by omega)
  rw [Nat.pow_two] at y
  rw [Nat.mul_succ]
  omega

theorem delivered (a : Ready x n s w q) (v : Layout x n) (m : Nat) (l : i≤w) :
    date x n (s*m) (n+2)<date x n (s*m) (indexOf n (q i)) ∧
    date x n (s*m) (indexOf n (q i)+2)<s*(m+1) := by
  refine ⟨programFirst a.toRanks v m i,due a m ?_⟩
  rcases Nat.eq_or_lt_of_le l with l|l
  · rw [l];exact Nat.le_refl _
  have := ordered a.toRanks v l
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
