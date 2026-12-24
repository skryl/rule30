import Rule30.CouplerStripeSelectBankVoteClockBins

/-! Only the two marked 28-cell words are tested. Before the
appropriate first return the moving suffix spells neither word. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Clock
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
def delay (r : Bool) : Nat := if r then 2048 else 1024

def free (x : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let y := Select.step x
    decide (y≠tail false) && decide (y≠tail true) && free y n

theorem returns (r : Bool) :
    Select.evolve (tail r) (delay r)=tail r ∧ free (tail r) (delay r-1)=true := by
  decide +revert +kernel

theorem before {x n : Nat} (h : free x n=true) (b : Bool) (u : Nat) (e : u<n) :
    Select.evolve x (u+1)≠tail b := by
  induction n generalizing x u with
  | zero => omega
  | succ n ih =>
    rw [free] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    cases u with
    | zero => cases b
              · exact h.1.1
              exact h.1.2
    | succ u =>
      rw [Nat.add_comm _ 1,Select.add]
      exact ih h.2 u (by omega)

theorem again (r : Bool) (k : Nat) :
    Select.evolve (tail r) (delay r*k)=tail r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Select.add,ih,(returns r).1]

theorem whenTail (r b : Bool) (t : Nat) :
    Select.evolve (tail r) t=tail b ↔ r=b ∧ t%delay r=0 := by
  have e : 0<delay r := by cases r <;> decide
  have u := Nat.mod_lt t e
  have d := Nat.div_add_mod t (delay r)
  conv => lhs; lhs; arg 2; rw [←d]
  rw [Select.add,again]
  by_cases z : t%delay r=0
  · rw [z,Select.evolve]
    cases r <;> cases b <;> decide
  have f := before (returns r).2 b (t%delay r-1) (by omega)
  rw [show t%delay r-1+1=t%delay r by omega] at f
  exact iff_of_false f (by omega)

end Rule30.WriteChain.Select.Bank.Vote.Clock
