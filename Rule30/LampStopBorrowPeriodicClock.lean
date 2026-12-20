import Rule30.LampStopBorrowPeriodic

/-! Equality at a stationary cut on regularly spaced rows is enough.
The intermediate rows agree a little farther west by the light cone. -/
namespace Rule30.LampStop.Borrow.Periodic

variable {x y : Row} {j : Int} {m n p : Nat}

theorem cone (h : ∀i : Int,i≤j → x i=y i) (t : Nat) (i : Int) (l : i+↑t≤j) :
    run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact h i (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem clocks (u : 0<m) (l : 0<p)
    (h : ∀k,n≤k → ∀i : Int,i≤j → run x (m*(k+p)) i=run x (m*k) i) :
    ∃a q : Nat,0<q ∧ a+q≤3^(m*(n+p)) ∧
      ∀i : Int,i≤j-↑m-↑a → x (i-↑q)=x i := by
  have e : ∀t,m*n≤t → ∀i : Int,j-↑m≤i → i≤j-↑m+1 → run x (t+m*p) i=run x t i := by
    intro t g i _ r
    have b := Nat.mod_lt t u
    have d := Nat.div_add_mod t m
    have f := h (t/m) ((Nat.le_div_iff_mul_le u).mpr (by rw [Nat.mul_comm];exact g))
    have a := cone f (t%m) i (by omega)
    rw [←run_add,←run_add,Nat.mul_add,d] at a
    rwa [show t+m*p=m*(t/m)+m*p+t%m by omega]
  rw [Nat.mul_add]
  exact west (Nat.mul_pos u l) e

end Rule30.LampStop.Borrow.Periodic
