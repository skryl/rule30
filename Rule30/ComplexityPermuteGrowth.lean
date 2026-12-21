import Rule30.ComplexityPermuteBound

/-! A width-independent upper bound for the explicit command count.
The main factor is 2 to the triangular number at the recursion depth. -/
namespace Rule30.Complexity.Uniform.Route.Permute.Link
set_option maxHeartbeats 3500000
set_option Elab.async false

def upper : Nat → Nat
  | 0 => 1
  | d+1 => (2*2^d+5)*upper d+1

def growth : Nat → Nat
  | 0 => 1
  | d+1 => 2*2^d*growth d

theorem exactGrowth (d : Nat) : growth d=2^(d*(d+1)/2) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : (d+1)*(d+1+1)/2=1+d+d*(d+1)/2 := by
      rw [Nat.succ_mul,Nat.mul_succ d (d+1)]
      omega
    rw [growth,ih,e,Nat.pow_add,Nat.pow_add,Nat.pow_one]

theorem less (n d : Nat) : units n d≤upper d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [units,upper]
    have e : limit n d≤2^d+2 := Nat.min_le_right _ _
    exact Nat.succ_le_succ (Nat.mul_le_mul (by omega) ih)

theorem factor (q : Nat) (l : 16≤q) : (2*q+6)*(2*q+5)≤4*q*(q+6) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [show 2*2=4 by rfl]
  omega

theorem inductionStep (q u k : Nat) (l : 16≤q)
    (h : (q+6)*(u+1)≤27*q*k) :
    (2*q+6)*((2*q+5)*u+1+1)≤27*(2*q)*(2*q*k) := by
  calc
    _ ≤ (2*q+6)*((2*q+5)*(u+1)) :=
      Nat.mul_le_mul_left _ (by rw [Nat.mul_add,Nat.mul_one];omega)
    _ = (2*q+6)*(2*q+5)*(u+1) := by rw [Nat.mul_assoc]
    _ ≤ 4*q*(q+6)*(u+1) := Nat.mul_le_mul_right _ (factor q l)
    _ = 4*q*((q+6)*(u+1)) := by rw [Nat.mul_assoc]
    _ ≤ 4*q*(27*q*k) := Nat.mul_le_mul_left _ h
    _ = 27*(2*q)*(2*q*k) := by
      rw [show 4=2*2 by rfl]
      simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem telescope (d : Nat) :
    (2^(d+4)+6)*(upper (d+4)+1)≤27*2^(d+4)*growth (d+4) := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    have l : 16≤2^(d+4) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤d+4)
    rw [show d+1+4=d+4+1 by omega,growth,upper,Nat.pow_succ,Nat.mul_comm (2^(d+4)) 2]
    exact inductionStep _ _ _ l ih

theorem uniform (n d : Nat) : units n d≤27*2^(d*(d+1)/2) := by
  rw [←exactGrowth]
  apply Nat.le_trans (less n d)
  by_cases h : d<4
  · have e : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide +kernel
  have e := telescope (d-4)
  rw [Nat.sub_add_cancel (by omega)] at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) : 0<2^d)
  rw [←Nat.mul_assoc,Nat.mul_comm _ 27]
  exact Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) e

end Rule30.Complexity.Uniform.Route.Permute.Link
