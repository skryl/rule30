import Rule30.TwoResidueShape

/-!
Base-six arithmetic needs one neighboring digit. Multiplication
brings in a bit or trit from below. Division brings it from above.
At position zero the missing lower digit is zero. No carry chain
crosses the register.
-/
namespace Rule30.Two.Six

abbrev Word := Nat → Nat

def digit (n : Nat) : Word := fun i => (n/6^i)%6
def prev (w : Word) : Word
  | 0 => 0
  | i+1 => w i

inductive Mode where
  | stay | twice | triple | half | third
  deriving DecidableEq, Repr

/-- Inputs in order of increasing place value. -/
def gate (mode : Mode) (a b c : Nat) := match mode with
  | .stay => b
  | .twice => 2*(b%3)+a/3
  | .triple => 3*(b%2)+a/2
  | .half => b/2+3*(c%2)
  | .third => b/3+2*(c%3)

def update (mode : Mode) (w : Word) : Word :=
  fun i => gate mode (prev w i) (w i) (w (i+1))

def arithmetic (mode : Mode) (n : Nat) := match mode with
  | .stay => n
  | .twice => 2*n
  | .triple => 3*n
  | .half => n/2
  | .third => n/3

theorem bounded (m : Mode) {a b c : Nat} (l : a<6) (r : b<6) :
    gate m a b c<6 := by cases m <;> simp only [gate] <;> omega

theorem low (n : Nat) : digit n 0=n%6 := by simp [digit]

theorem higher (n i : Nat) : digit n (i+1)=n/6^i/6%6 := by
  rw [digit,Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem twice (n i : Nat) :
    digit (2*n) (i+1)=2*(digit n (i+1)%3)+digit n i/3 := by
  have h : 2*n/6^(i+1)=n/6^i/3 := by
    rw [Nat.pow_succ,show 6^i*6=2*(6^i*3) by omega,Nat.mul_div_mul_left _ _ (by omega),
      Nat.div_div_eq_div_mul]
  rw [digit,h,higher,digit]
  omega

theorem triple (n i : Nat) :
    digit (3*n) (i+1)=3*(digit n (i+1)%2)+digit n i/2 := by
  have h : 3*n/6^(i+1)=n/6^i/2 := by
    rw [Nat.pow_succ,show 6^i*6=3*(6^i*2) by omega,Nat.mul_div_mul_left _ _ (by omega),
      Nat.div_div_eq_div_mul]
  rw [digit,h,higher,digit]
  omega

theorem half (n i : Nat) : digit (n/2) i=digit n i/2+3*(digit n (i+1)%2) := by
  rw [higher,digit,digit,Nat.div_div_eq_div_mul,Nat.mul_comm 2 (6^i),← Nat.div_div_eq_div_mul]
  omega

theorem third (n i : Nat) : digit (n/3) i=digit n i/3+2*(digit n (i+1)%3) := by
  rw [higher,digit,digit,Nat.div_div_eq_div_mul,Nat.mul_comm 3 (6^i),← Nat.div_div_eq_div_mul]
  omega

theorem local_digit (m : Mode) (n : Nat) : update m (digit n)=digit (arithmetic m n) := by
  funext i
  cases m with
  | stay => rfl
  | twice =>
    cases i with
    | zero => simp only [update,gate,arithmetic,prev,low];omega
    | succ i => exact (twice n i).symm
  | triple =>
    cases i with
    | zero => simp only [update,gate,arithmetic,prev,low];omega
    | succ i => exact (triple n i).symm
  | half => exact (half n i).symm
  | third => exact (third n i).symm

end Rule30.Two.Six
