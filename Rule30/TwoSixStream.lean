import Rule30.TwoSixMachine

/-!
A finite, left-to-right digit sweep. It keeps a mode and two digits
when emitting the output for the previous digit. It appends exactly
one digit each pass, regardless of the control and data.
-/
namespace Rule30.Two.Six

def data (xs : List Nat) : Word := fun i => xs[i]?.getD 0

def below (left : Nat) (xs : List Nat) : Word
  | 0 => left
  | i+1 => data xs i

def sweep (m : Mode) (a : Nat) : List Nat → List Nat
  | [] => [gate m a 0 0]
  | b::xs => gate m a b (data xs 0) :: sweep m b xs

theorem length (m : Mode) (a : Nat) (xs : List Nat) :
    (sweep m a xs).length=xs.length+1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp only [sweep,List.length_cons,ih]

theorem scanned (m : Mode) (a : Nat) (xs : List Nat) (i : Nat) :
    data (sweep m a xs) i=gate m (below a xs i) (data xs i) (data xs (i+1)) := by
  induction xs generalizing a i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => cases m <;> simp [sweep,data,gate,below]
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have e : below b xs i=data (b::xs) i := by cases i <;> rfl
      change data (sweep m b xs) i=gate m (data (b::xs) i) (data xs i) (data xs (i+1))
      rw [ih,e]

theorem output (m : Mode) (xs : List Nat) :
    data (sweep m 0 xs)=update m (data xs) := by
  funext i
  rw [scanned]
  cases i <;> rfl

def Allowed (xs : List Nat) := ∀ i, data xs i<6

theorem digits {xs : List Nat} {n : Nat} (h : data xs=digit n) : Allowed xs := by
  intro i
  rw [h,digit]
  exact Nat.mod_lt _ (by decide)

theorem safe (m : Mode) {xs : List Nat} (h : Allowed xs) : Allowed (sweep m 0 xs) := by
  intro i
  rw [output]
  exact bounded _ (by cases i with | zero => exact (by decide : 0<6) | succ i => exact h i) (h i)

def seed : Nat → List Nat
  | 0 => [1]
  | x+1 => sweep .twice 0 (seed x)

def input (x : Nat) : Nat → List Nat
  | 0 => seed x
  | y+1 => sweep .triple 0 (input x y)

theorem initial (x y : Nat) : data (input x y)=digit (Prime.pack x y) := by
  induction y with
  | zero =>
    rw [input]
    induction x with
    | zero =>
      change data [1]=digit 1
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        have u : 1<6^(i+1) := by
          rw [Nat.pow_succ]
          have := Nat.pow_pos (by decide : 0<6) (n:=i)
          omega
        simp [data,digit,Nat.div_eq_of_lt u]
    | succ x ih => rw [seed,output,ih,local_digit,Prime.incX];rfl
  | succ y ih => rw [input,output,ih,local_digit,Prime.incY];rfl

theorem width (x y : Nat) : (input x y).length=x+y+1 := by
  induction y with
  | zero =>
    rw [input]
    induction x with
    | zero => rfl
    | succ x ih => rw [seed,length,ih]
  | succ y ih => rw [input,length,ih];omega

end Rule30.Two.Six
