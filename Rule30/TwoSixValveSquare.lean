import Rule30.TwoSixValveDualPulsePredict

/-!
Store five times the ordinary product. This leaves both divisibility
tests unchanged. At even exponents the low symbol consists of the
two register predicates with a permanent zero between them.
-/
namespace Rule30.Two.Six.Valve.Square
variable {Q : Type}

def number (x y : Nat) := 5*Prime.pack x y

def base : Nat → List Nat
  | 0 => [5]
  | x+1 => sweep .twice 0 (base x)

def word (x : Nat) : Nat → List Nat
  | 0 => base x
  | y+1 => sweep .triple 0 (word x y)

def start (c : Config Q) : Finite.Record Q := (c.pc,word c.x c.y)
def model (c : Config Q) : State Q := ⟨c.pc,digit (number c.x c.y)⟩

theorem incX (x y : Nat) : number (x+1) y=2*number x y := by
  rw [number,number,Prime.incX,Nat.mul_left_comm]

theorem incY (x y : Nat) : number x (y+1)=3*number x y := by
  rw [number,number,Prime.incY,Nat.mul_left_comm]

theorem first (x y : Nat) :
    (digit (number x y) 0%2=0 ↔ x≠0) ∧ (digit (number x y) 0%3=0 ↔ y≠0) := by
  rw [Six.low,number,←Prime.testX x y,←Prime.testY x y]
  omega

theorem read (x y : Nat) : data (word x y)=digit (number x y) := by
  induction y with
  | zero =>
    rw [word]
    induction x with
    | zero =>
      change data [5]=digit 5
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        have e : 5<6^(i+1) := by
          rw [Nat.pow_succ]
          have := Nat.pow_pos (by decide : 0<6) (n:=i)
          omega
        simp [data,digit,Nat.div_eq_of_lt e]
    | succ x ih => rw [base,Six.output,ih,local_digit,incX];rfl
  | succ y ih => rw [word,Six.output,ih,local_digit,incY];rfl

theorem size (x y : Nat) : (word x y).length=x+y+1 := by
  induction y with
  | zero =>
    rw [word]
    induction x with
    | zero => rfl
    | succ x ih => rw [base,Six.length,ih]
  | succ y ih => rw [word,Six.length,ih];omega

theorem tick (p : Q → Instr Q) (c : Config Q) :
    Six.next p (model c)=model (Two.step p c) := by
  obtain ⟨q,x,y⟩ := c
  simp only [Six.next,Two.step,model,local_digit]
  cases p q with
  | halt => rfl
  | incX a => rw [incX];rfl
  | incY a => rw [incY];rfl
  | decX a b =>
    simp only [Six.select,(first x y).1]
    cases x with
    | zero => rfl
    | succ x => simp [arithmetic,incX,Nat.mul_div_cancel_left]
  | decY a b =>
    simp only [Six.select,(first x y).2]
    cases y with
    | zero => rfl
    | succ y => simp [arithmetic,incY,Nat.mul_div_cancel_left]

theorem loaded (c : Config Q) : Finite.view (start c)=model c := by
  rw [Finite.view,start,model,read]

theorem view (p : Q → Instr Q) (c : Config Q) (n : Nat) :
    Finite.view (iterateSource (Finite.step p) (start c) n)=
      model (iterateSource (Two.step p) c n) := by
  induction n with
  | zero => exact loaded _
  | succ n ih => rw [Log.next_step,Finite.tick,ih,tick,Log.next_step]

theorem leading (x y : Nat) :
    number (2*x) (2*y)%6=
      if x=0 then (if y=0 then 5 else 3) else (if y=0 then 2 else 0) := by
  induction x with
  | zero =>
    induction y with
    | zero => rfl
    | succ y ih =>
      rw [Nat.mul_succ,incY,incY]
      by_cases y0 : y=0 <;> simp [y0] at ih ⊢ <;> omega
  | succ x ih =>
    rw [Nat.mul_succ,incX,incX]
    by_cases x0 : x=0 <;> by_cases y0 : y=0 <;> simp [x0,y0] at ih ⊢ <;> omega

theorem symbol (x y : Nat) :
    Dual.symbol (digit (number (2*x) (2*y)) 0)=Log.triple (decide (x=0)) false (decide (0<y)) := by
  rw [Six.low,leading]
  cases x <;> cases y <;> simp <;> rfl

end Rule30.Two.Six.Valve.Square
