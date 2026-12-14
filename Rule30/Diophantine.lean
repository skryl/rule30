import Rule30.Polynomial

/-!
A reduction from polynomial verification on natural tuples to physical
Rule 30 sampling. Only the input and a proposed witness enter the seed.
The existential quantifier in the last theorem is *over seeds*. Finding a
witness inside one Rule 30 trajectory remains a separate problem.
-/
namespace Rule30.Diophantine
open Polynomial

def assignment (xs : List Nat) (i : Nat) := xs[i]?.getD 0
def unary (xs : List Nat) : Inputs := fun i => List.replicate (assignment xs i) .pos

/-- Interpret an expression on a finite tuple of naturals by ordinary
integer arithmetic. Unused or absent coordinates are zero. -/
def value (xs : List Nat) : Expr → Int
  | .one => 1
  | .var i => ↑(assignment xs i)
  | .neg p => -value xs p
  | .add p q => value xs p + value xs q
  | .mul p q => value xs p * value xs q

theorem interpret (xs : List Nat) (p : Expr) :
    eval (unary xs) p = value xs p := by
  induction p with
  | var i =>
    have hi (n : Nat) : Balance.height (List.replicate n .pos) = ↑n := by
      induction n with
      | zero => simp [Balance.height]
      | succ n ih =>
        unfold Balance.height at *
        rw [List.replicate_succ,List.count_cons,List.count_cons]
        simp at *
        omega
    exact hi _
  | _ => simp_all [eval,value]

def translate (x : Row) (k : Int) : Row := fun i => x (i+k)

theorem translated (x : Row) (k : Int) (t : Nat) (i : Int) :
    run (translate x k) t i = run x t (i+k) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    rw [show i-1+k=i+k-1 by omega,show i+1+k=i+k+1 by omega]

def atTime (p : Expr) (xs : List Nat) :=
  Countdown.tick (ZeroTest.slot (cost (assignment xs) (squared p) 6))

theorem schedule (p : Expr) (xs : List Nat) : atTime p xs = poll (unary xs) p := by
  have len : lengths (unary xs) = assignment xs := by
    funext i
    simp [lengths,unary]
  rw [poll,size,len]
  rfl

def seed (p : Expr) (xs : List Nat) :=
  translate (test (unary xs) p []) (↑(atTime p xs)+8)

theorem finite (p : Expr) (xs : List Nat) :
    ∃ a b : Int, (∀ i < a, seed p xs i = false) ∧ ∀ i ≥ b, seed p xs i = false := by
  obtain ⟨left,right⟩ := Polynomial.finite (unary xs) p []
  let n := size (unary xs) (squared p)
  let d : Int := ↑(atTime p xs)+8
  refine ⟨-24-d,83+↑(326*(3*n+1)+20*ZeroTest.padding n)-d,?_,?_⟩
  · intro i hi
    apply left (i+d)
    simp only [Channel.span]
    omega
  · intro i hi
    exact right (i+d) (by unfold n at hi; omega)

/-- A zero bit at one fixed site and the prescribed time verifies this tuple. -/
theorem check (p : Expr) (xs : List Nat) :
    run (seed p xs) (atTime p xs) 0 = false ↔ value xs p = 0 := by
  rw [seed,translated,Int.zero_add,schedule,← interpret]
  exact probe _ _ _

def Represents (R : Nat → Prop) (p : Expr) (k : Nat) :=
  ∀ x, R x ↔ ∃ ys : List Nat, ys.length = k ∧ value (x::ys) p = 0

def Accepts (p : Expr) (k x : Nat) :=
  ∃ ys : List Nat, ys.length = k ∧
    run (seed p (x::ys)) (atTime p (x::ys)) 0 = false

theorem reduction {R : Nat → Prop} {p : Expr} {k : Nat} (rep : Represents R p k) (x : Nat) :
    R x ↔ Accepts p k x := by
  simp only [rep x,Accepts,check]

end Rule30.Diophantine
