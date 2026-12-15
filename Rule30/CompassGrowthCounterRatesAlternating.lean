import Rule30.CompassGrowthCounterRatesReturn

/-!
For X equal to 2^r−1, all r positive legs end with an actual
odd return. The payment rates therefore alternate on the same
uninterrupted trajectory. The prepared line has linear length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates

def allOnes (r : Nat) := 2^r-1

theorem successor (r : Nat) : allOnes (r+1)=2*allOnes r+1 := by
  have f : 0<2^r := Nat.pow_pos (by decide)
  rw [allOnes,allOnes,Nat.pow_succ]
  omega

def quotient (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => quotient x i/2

def history (x y : Nat) : Nat → List Pins
  | 0 => boot y
  | i+1 => history x y i ++ leg (quotient x i)

def date (x y i : Nat) := (history x y i).length

theorem visits (x y i : Nat) (h : ∀ j<i,0<quotient x j) :
    Visit x y (history x y i) (quotient x i) := by
  induction i with
  | zero => exact first x y
  | succ i ih =>
    rw [history,quotient]
    exact (ih (fun j l => h j (by omega))).following (h i (by omega))

theorem remainder (r i : Nat) (h : i≤r) : quotient (allOnes r) i=allOnes (r-i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [quotient,ih (by omega),show r-i=r-(i+1)+1 by omega,successor]
    omega

theorem odd_at (r i : Nat) (a : i<r) : odd (quotient (allOnes r) i)=true := by
  rw [odd,remainder r i (by omega),show r-i=r-(i+1)+1 by omega,successor]
  simp

theorem alternating (r y i : Nat) (b : Bool) (a : i<r) :
    let x := allOnes r
    wire x y b (date x y (i+1))= !(wire x y b (date x y i)) := by
  have u := visits (allOnes r) y i (fun j l => positive (odd_at r j (by omega)))
  dsimp only
  rw [date,date,history,List.length_append,u.choice b (positive (odd_at r i a)),
    odd_at r i a,Bool.xor_true]

theorem boot_length (y : Nat) : (boot y).length=y+1 := by
  induction y with
  | zero => rfl
  | succ y ih => rw [boot,List.length_cons,ih]

theorem push_length (n : Nat) : (push n).length=4*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [push,List.length_append,passes,List.length_replicate,ih];omega

theorem pull_length (n : Nat) : (pull n).length≤spent n+2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => decide
    | n+2 =>
      have f := ih n (by omega)
      rw [pull,List.length_append,passes,List.length_replicate]
      unfold spent at *
      omega

theorem chain_length (x : Nat) : (chain x).length≤19*x+4 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases x with
    | zero => rw [chain];decide
    | succ x =>
      have r := ih ((x+1)/2) (by omega)
      have f := pull_length (x+1)
      rw [chain,List.length_append,leg,List.length_append,push_length]
      unfold spent at *
      omega

theorem linear (x y : Nat) : count x y≤19*x+y+5 := by
  rw [count,script,List.length_append,boot_length]
  have := chain_length x
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
