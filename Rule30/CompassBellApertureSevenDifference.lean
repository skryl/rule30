import Rule30.CompassBellApertureSevenTrial

/-!
A clocked prefix sum over four residues. With N a power of two,
N iterations act as the identity on the first N/2 data positions.
The preceding two iterations expose both needed differences.
-/
namespace Rule30.Watched.Control.Seven.Scan

abbrev Digit := Fin 4
abbrev Line := Nat → Digit

def lag (x : Line) (n i : Nat) : Digit := if n≤i then x (i-n) else 0
def D (x : Line) : Line := fun i => x i-lag x 1 i
def P (x : Line) : Line
  | 0 => x 0
  | i+1 => P x i+x (i+1)

def power (f : Line → Line) (x : Line) : Nat → Line
  | 0 => x
  | n+1 => f (power f x n)

theorem power_add (f : Line → Line) (x : Line) (k n : Nat) :
    power f x (k+n)=power f (power f x k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,power,ih,power]

theorem inverse (x : Line) : D (P x)=x := by
  funext i
  cases i with
  | zero => exact (show ∀ a : Digit,a-0=a by decide) _
  | succ i =>
    rw [D,P,lag,if_pos (by omega),Nat.add_sub_cancel]
    exact (show ∀ a b : Digit,a+b-a=b by decide) _ _

theorem invert (x : Line) (n : Nat) : power D (power P x n) n=x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_comm n 1,power_add D]
    change power D (D (power P x (1+n))) n=x
    rw [Nat.add_comm 1 n,power,inverse]
    exact ih

theorem lag_add (x : Line) (m n i : Nat) :
    lag (lag x n) m i=lag x (m+n) i := by
  by_cases h : m+n≤i
  · rw [lag,if_pos (by omega),lag,if_pos (by omega),lag,if_pos h,
      show i-m-n=i-(m+n) by omega]
  simp only [lag,if_neg h]
  by_cases a : m≤i
  · rw [if_pos a,if_neg (by omega)]
  rw [if_neg a]

theorem difference (x : Line) (i : Nat) :
    D (D x) i=x i-lag x 1 i-lag x 1 i+lag x 2 i := by
  have l : lag (D x) 1 i=lag x 1 i-lag x 2 i := by
    rw [←lag_add x 1 1,lag,lag,lag]
    split
    · rfl
    decide
  rw [D,l,D]
  exact (show ∀ a b c : Digit, a-b-(b-c)=a-b-b+c by decide) _ _ _

theorem square (x : Line) (k i : Nat) :
    let r := 2^k
    power D x (2*r) i=x i+2*lag x r i+lag x (2*r) i := by
  induction k generalizing x i with
  | zero =>
    change D (D x) i=x i+2*lag x 1 i+lag x 2 i
    rw [difference]
    exact (show ∀ a b c : Digit,a-b-b+c=a+2*b+c by decide) _ _ _
  | succ k ih =>
    let r := 2^k
    let y := power D x (2*r)
    have l (j : Nat) :
        lag y j i=lag x j i+2*lag x (j+r) i+lag x (j+2*r) i := by
      rw [←lag_add x j r,←lag_add x j (2*r)]
      simp only [lag]
      by_cases b : j≤i
      · simp only [if_pos b]
        exact ih x _
      simp only [if_neg b]
      decide
    dsimp only
    rw [show 2^(k+1)=2*r by rw [Nat.pow_succ,Nat.mul_comm],
      show 2*(2*r)=2*r+2*r by omega,power_add]
    change power D y (2*r) i=_
    have sq : power D y (2*r) i=y i+2*lag y r i+lag y (2*r) i := by
      exact ih y i
    rw [sq,l,l,show r+r=2*r by omega,show 2*r+r=r+2*r by omega]
    have b : y i=x i+2*lag x r i+lag x (2*r) i := ih x i
    rw [b]
    exact (show ∀ a b c d e : Digit,
      a+2*b+c+2*(b+2*c+d)+(c+2*d+e)=a+2*c+e by decide +kernel) _ _ _ _ _

end Rule30.Watched.Control.Seven.Scan
