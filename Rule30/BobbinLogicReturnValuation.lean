import Rule30.BobbinLogicTailTrioCall

/-! A three-way program can read the first nonzero base-five digit
of the exponent in a population of size `5^k + 3`. Its input promise
uses the two possible answers 1 and 3. The arithmetic here does not
assume a way to regenerate the two Bobbin controllers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation
set_option Elab.async false
set_option maxHeartbeats 1000000

private def bump (x : Nat) :=
  2*x + 10*(x*x) + 25*(x*(x*x)) + 25*(x*(x*(x*x)))

private theorem fifth (x : Nat) : (1+5*x)^5=1+5*(5*x*(1+5*bump x)) := by
  rw [show (1+5*x)^5=(1+5*x)*(1+5*x)*(1+5*x)*(1+5*x)*(1+5*x) by
    simp only [show 5=Nat.succ 4 by rfl, show 4=Nat.succ 3 by rfl,
      show 3=Nat.succ 2 by rfl, show 2=Nat.succ 1 by rfl, Nat.pow_succ,Nat.pow_zero,Nat.one_mul]]
  simp only [bump,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,
    Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  simp only [←Nat.mul_assoc]
  omega

theorem lift (t : Nat) : ∃w, 6^(5^t)=1+5*(5^t*(1+5*w)) := by
  induction t with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨w,h⟩ := ih
    let z := bump (5^t*(1+5*w))
    refine ⟨w+z+5*w*z,?_⟩
    rw [Nat.pow_succ,Nat.pow_mul,h,fifth]
    have a : (1+5*w)*(1+5*z)=1+5*(w+z+5*w*z) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
      ac_rfl
    rw [←a]
    dsimp only [z]
    ac_rfl

private theorem spread (a w u : Nat) :
    ∃v, (1+5*(a*(1+5*w)))^u=1+5*(a*(u+5*v)) := by
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨v+w+a*(u+5*v)*(1+5*w),?_⟩
    rw [Nat.pow_succ,h]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    ac_rfl

/-- The quotient after the first group of calls still carries the
leading nonzero digit, at exactly the depth it had in the exponent. -/
theorem first (t u : Nat) :
    ∃v, 6^(5^t*u)=1+5*(5^t*(u+5*v)) := by
  obtain ⟨w,h⟩ := lift t
  rw [Nat.pow_mul,h]
  exact spread _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation
