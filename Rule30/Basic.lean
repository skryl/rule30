import Std

namespace Rule30

abbrev Row := Int → Bool

def localRule (a b c : Bool) := a ^^ (b || c)

def step (x : Row) (i : Int) := localRule (x (i-1)) (x i) (x (i+1))

def run (x : Row) : Nat → Row
  | 0 => x
  | t+1 => step (run x t)

theorem run_add (x : Row) (t u : Nat) : run x (t+u) = run (run x t) u := by
  induction u with
  | zero => rfl
  | succ u ih => exact congrArg step ih

end Rule30
