import Rule30.TwoReachFirstGlobalCharge

/-!
The budget for dimension n through release D is at most a fraction
1/2^(n+1) of D². Use a natural-number telescoping sum. Every stage,
including an empty one, also has two physical marker commands.
-/
namespace Rule30.Two.Reach.First.Global

def total (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total d n+bill d n

theorem step_total (cycle : Barrington.Cycle) (t n : Nat) :
    total t n+(Unique.choose (List.range n) (table t) cycle).length≤total (t+1) n := by
  induction n with
  | zero => simp [total,Unique.choose]
  | succ n ih =>
    have b := bill_step_cycle cycle t n
    unfold Unique.choose at *
    rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,total,total]
    omega

private theorem scaled (d n : Nat) : 2^n*total d n+d*d≤2^n*(d*d) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have u := bill_bound d n
    rw [total,Nat.mul_add,show 2^(n+1)=2*2^n by rw [Nat.pow_succ,Nat.mul_comm],
      Nat.mul_assoc 2,Nat.mul_assoc 2,Nat.mul_assoc 2]
    rw [show 2^(n+1)=2*2^n by rw [Nat.pow_succ,Nat.mul_comm],Nat.mul_assoc] at u
    omega

theorem total_bound (d n : Nat) : total d n≤d*d := by
  have h := scaled d n
  exact Nat.le_of_mul_le_mul_left (by omega : 2^n*total d n≤2^n*(d*d)) (Nat.two_pow_pos _)

theorem used (t : Nat) : Flow.count stages t≤total (t+1) (t+1)+2*(t+1) := by
  unfold Flow.count
  induction t with
  | zero =>
    have g := step_total .a 0 1
    rw [Flow.series,List.length_append,show (Flow.mark (α:=Barrington.Uniform.Atom)).length=2 by rfl]
    change (Unique.choose (List.range 1) (table 0) .a).length+2≤total (0+1) 1+2
    omega
  | succ t ih =>
    have g := step_total .a (t+1) (t+1+1)
    rw [total] at g
    rw [Flow.series,List.length_append,List.length_append,
      show (Flow.mark (α:=Barrington.Uniform.Atom)).length=2 by rfl]
    rw [show stages (t+1)=Unique.choose (List.range (t+1+1)) (table (t+1)) .a by rfl]
    omega

theorem size (t : Nat) : Flow.count stages t≤(t+1)*(t+1)+2*(t+1) :=
  Nat.le_trans (used t) (Nat.add_le_add_right (total_bound _ _) _)

theorem time (t : Nat) : Flow.tick stages t≤39*((t+1)*(t+1)+2*(t+1)) :=
  Nat.mul_le_mul_left _ (size t)

end Rule30.Two.Reach.First.Global
