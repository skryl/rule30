import Rule30.TransitTapLaw

/-!
The base-two logarithm of a period has mean between 2n/5 and
(2n+3)/5 under the uniform zero-clock action. A bounded correction
gives a statistic whose mean and second-moment bound are exact
finite-width statements.
-/
namespace Rule30.Controlled.Exact.Lift
open Arithmetic Codes

def Phase.credit : Phase → Nat
  | .clear => 3
  | .one => 2
  | .blocked => 0

def adjusted (r : Log) : Nat := 5*r.count + r.phase.credit

theorem fair_credit (r : Log) :
    advance adjusted r = 2*adjusted r + 4 := by
  rcases r with ⟨p,n,b⟩
  cases p <;> simp [advance,adjusted,coin,Log.write,Phase.advance,Phase.allowed,Phase.credit] <;>
    omega

theorem credit_bound (r : Log) : 5*r.count ≤ adjusted r ∧ adjusted r ≤ 5*r.count + 3 := by
  unfold adjusted
  cases r.phase <;> simp [Phase.credit]

theorem model_le (n : Nat) {f g : Log → Nat} (h : ∀ r, f r ≤ g r) :
    model n f ≤ model n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [model,model]
    exact ih (fun r => Nat.add_le_add (h _) (h _))

theorem model_add (n : Nat) (f g : Log → Nat) :
    model n (fun r => f r + g r) = model n f + model n g := by
  rw [fair,fair,fair,each_add]

theorem model_scale (n k : Nat) (f : Log → Nat) :
    model n (fun r => k*f r) = k*model n f := by
  rw [fair,fair,each_scale]

theorem model_const (n k : Nat) : model n (fun _ => k) = 2^n*k := by
  rw [fair,each_const]

theorem mean (n : Nat) : model n adjusted = 2^n*(2*n+3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [model,show advance adjusted = fun r => 2*adjusted r+4 from funext fair_credit,
      model_add,model_scale,model_const,ih,Nat.pow_succ]
    rw [← Nat.mul_assoc,Nat.mul_comm 2 (2^n),Nat.mul_assoc,← Nat.mul_add,Nat.mul_assoc]
    congr 1

theorem mean_bounds (n : Nat) :
    2^n*(2*n) ≤ 5*model n Log.count ∧ 5*model n Log.count ≤ 2^n*(2*n+3) := by
  have a := model_le n (f:=fun r => 5*r.count) (g:=adjusted) (fun r => (credit_bound r).1)
  have b := model_le n (f:=adjusted) (g:=fun r => 5*r.count+3) (fun r => (credit_bound r).2)
  rw [model_scale,mean] at a
  rw [mean,model_add,model_scale,model_const,Nat.mul_add] at b
  omega

theorem mean_score (x : Tape) (n : Nat) :
    2^(offset n)*(2*n) ≤ 5*score x n Log.count ∧
    5*score x n Log.count ≤ 2^(offset n)*(2*n+3) := by
  have l := Nat.mul_le_mul_left (2^(offset n)) (mean_bounds n).1
  have h := Nat.mul_le_mul_left (2^(offset n)) (mean_bounds n).2
  rw [Nat.mul_left_comm _ 5,← law x n Log.count] at l h
  rw [Nat.mul_left_comm 5,Nat.mul_left_comm _ (2^n)] at l
  rw [Nat.mul_left_comm 5,Nat.mul_left_comm (2^(offset n)) (2^n)] at h
  exact ⟨Nat.le_of_mul_le_mul_left l (Nat.pow_pos (by decide)),
    Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))⟩

def square (r : Log) := adjusted r*adjusted r

private theorem expand (a b : Nat) :
    (a+b)*(a+b) = a*a + 2*(a*b) + b*b := by
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a,Nat.two_mul]
  omega

theorem square_credit (r : Log) :
    advance square r ≤ 2*square r + 8*adjusted r + 16 := by
  rcases r with ⟨p,n,b⟩
  cases p <;>
    simp only [advance,square,adjusted,coin,Log.write,Phase.advance,Phase.allowed,
      Phase.credit,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.mul_add,Nat.mul_one] <;>
    simp only [expand,Nat.mul_add,Nat.add_mul] <;> omega

theorem second (n : Nat) :
    model n square ≤ 2^n*((2*n+3)*(2*n+3)+4*n) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [model]
    refine Nat.le_trans (model_le n (f:=advance square)
      (g:=fun r => 2*square r + 8*adjusted r+16) square_credit) ?_
    rw [model_add,model_add,model_scale,model_scale,model_const,mean,Nat.pow_succ]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ih) _) _) ?_
    rw [Nat.mul_left_comm 2 (2^n),Nat.mul_left_comm 8 (2^n),
      ← Nat.mul_add,← Nat.mul_add,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    simp only [Nat.succ_eq_add_one,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

end Rule30.Controlled.Exact.Lift
