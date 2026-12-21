import Rule30.ComplexitySharedSize

/-! Solve both recurrences without division. The bounds concern the
length of the explicit input and its run time. -/
namespace Rule30.Complexity.Uniform.Route.Shared
set_option maxHeartbeats 4200000
set_option Elab.async false

theorem total (n d : Nat) :
    units n true (d+1) true=1+3*n*units n true d true := by
  rw [units,show 3*n=n+n+n by omega,Nat.add_mul,Nat.add_mul]
  simp only [if_true,Nat.mul_add]

theorem geometric (n d : Nat) :
    units n true (d+1) true=units n true d true+(3*n)^(d+1) := by
  induction d with
  | zero => rw [total,units,Nat.pow_one];simp
  | succ d ih =>
    rw [total,ih,Nat.mul_add,←Nat.add_assoc,←total,Nat.pow_succ _ (d+1),Nat.mul_comm _ (3*n),ih]

theorem difference (n d : Nat) :
    units n false d false+(2*n)^d=units n false d true+n*(2*n)^d := by
  induction d with
  | zero => simp [units,Nat.add_comm]
  | succ d ih =>
    have z := congrArg (fun a => n*a) ih
    dsimp only at z
    rw [units,units,Nat.pow_succ,show 2*n=n+n by omega]
    rw [show 2*n=n+n by omega] at z
    simp [Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at z ⊢
    omega

theorem sum (n d : Nat) :
    n*units n false d true+units n false d false=2*n*(3*n+1)^d := by
  induction d with
  | zero => simp [units];omega
  | succ d ih =>
    rw [units,units,Nat.pow_succ,←Nat.mul_assoc,←ih]
    rw [show 3*n+1=n+n+n+1 by omega]
    simp [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm,
      Nat.mul_left_comm,Nat.mul_assoc]
    omega

theorem formula (n d : Nat) :
    (n+1)*units n false d true+n*(2*n)^d=2*n*(3*n+1)^d+(2*n)^d := by
  rw [←sum,Nat.add_mul,Nat.one_mul]
  have z := difference n d
  omega

theorem bound (n d : Nat) : units n false d true≤2*(3*n+1)^d := by
  have h := sum n d
  cases n with
  | zero =>
    cases d with
    | zero => decide
    | succ d =>
      have s := sum 0 d
      simp [units] at s ⊢
      omega
  | succ n =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [←Nat.mul_assoc,Nat.mul_comm _ 2]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h)

end Rule30.Complexity.Uniform.Route.Shared
