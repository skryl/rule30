import Rule30.TwoSixValveRotorPeriod

/-!
A genuine two-test loop. On the positive arm DECX and DECY
are followed by INCX and INCY. Entering with zero X takes a
second zero test and returns without changing the counters.
Only the second instruction can reach the halt label.
-/
namespace Rule30.Two.Six.Valve.Rotor

def program : Ray.Table 5 := fun q =>
  if q=0 then .decX 1 2
  else if q=1 then .decY 3 4
  else if q=2 then .decX 0 0
  else if q=3 then .incX 5
  else if q=4 then .halt
  else .incY 0

def start (x y : Nat) : Ray.State 5 := ⟨0,x,y⟩

def first (x y : Nat) : Ray.State 5 :=
  ⟨if positive x then 1 else 2,x-1,y⟩

def second (x y : Nat) : Ray.State 5 :=
  ⟨if positive x then (if positive y then 3 else 4) else 0,
   x-1,if positive x then y-1 else y⟩

def third (x y : Nat) : Ray.State 5 :=
  ⟨if positive x then 5 else 2,x,if positive x then y-1 else y⟩

def Live (x y : Nat) := 0<x → 0<y

def state (x y n : Nat) := iterateSource (Two.step program) (start x y) n

variable {x y : Nat}

theorem testX (x y : Nat) : Two.step program (start x y)=first x y := by
  cases x <;> simp [Two.step,start,program,first,positive]

theorem testY (x y : Nat) : Two.step program (first x y)=second x y := by
  cases x <;> cases y <;> simp [Two.step,first,program,second,positive]

theorem stop (x y : Nat) : Two.stopped program (second x y) ↔ 0<x ∧ y=0 := by
  cases x <;> cases y <;> simp [Two.stopped,second,positive,program]

theorem raiseX (h : Live x y) : Two.step program (second x y)=third x y := by
  cases x with
  | zero => rfl
  | succ x =>
    cases y with
    | zero => exact False.elim (Nat.lt_irrefl 0 (h (by omega)))
    | succ => simp [Two.step,second,third,positive,program]

theorem raiseY (h : Live x y) : Two.step program (third x y)=start x y := by
  cases x with
  | zero => rfl
  | succ x =>
    cases y with
    | zero => exact False.elim (Nat.lt_irrefl 0 (h (by omega)))
    | succ => simp [Two.step,third,start,positive,program]

theorem restart (h : Live x y) (n : Nat) : state x y (n+4)=state x y n := by
  rw [state,iterateSource,testX,iterateSource,testY,iterateSource,raiseX h,
    iterateSource,raiseY h]
  rfl

theorem live (h : Live x y) (n : Nat) : ¬Two.stopped program (state x y n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : 4≤n
    · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
      rw [e,Nat.add_comm,restart h]
      exact ih k (by omega)
    have r : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases r with rfl|rfl|rfl|rfl
    · exact (by decide : Instr.decX (1 : Fin 6) 2≠.halt)
    · rw [state,iterateSource,testX,iterateSource]
      cases x <;> simp [Two.stopped,first,program,positive]
    · rw [state,iterateSource,testX,iterateSource,testY,iterateSource,stop]
      unfold Live at h;omega
    rw [state,iterateSource,testX,iterateSource,testY,iterateSource,raiseX h,iterateSource]
    cases x <;> simp [Two.stopped,third,program,positive]

theorem halts (x y : Nat) :
    Halts (Two.step program) (Two.stopped program) (start x y) ↔ 0<x ∧ y=0 := by
  constructor
  · rintro ⟨n,h⟩
    by_cases g : Live x y
    · exact False.elim (live g n h)
    unfold Live at g;omega
  intro h
  exact ⟨2,by rw [iterateSource,testX,iterateSource,testY,iterateSource,stop];exact h⟩

end Rule30.Two.Six.Valve.Rotor
