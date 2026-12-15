import Rule30.CompassBellApertureSevenCircuitPhases

/-!
At tick 774 the ordinary orbit contains a copy of the complement
of b at site 15N+2. Flipping only this generated bit sends the
disturbance into one of four different delayed trajectories.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet.Revise

def site (N : Nat) : Int := 15*N+2

def intervene (N : Nat) (s : Row) := flip (run s 774) (site N)

def reset (N : Nat) (a b : Bool) := run (intervene N (flight N a b)) 3

def base (a b : Bool) : Nat :=
  if a then if b then 12 else 3 else if b then 2 else 3

def delay (a b : Bool) : Nat :=
  if a then if b then 261 else 178 else if b then 58 else 49

def due (N : Nat) (a b : Bool) := 763+7*delay a b+70*N

def count (a b : Bool) := delay a b-2+10*base a b

def before (N : Nat) (a b : Bool) (m : Nat) :=
  Motion.result (portion 0 774) (capture (flight N a b) (m+3+774))

def filtered (N : Nat) (a b : Bool) (m : Nat) :=
  Motion.result (portion 774 3) (before N a b m ^^^ 2^(15*N+1))

def course (a b : Bool) :=
  journey (count a b) (filtered (base a b) a b (38+7*count a b))

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private theorem route00 : course false false=true := by decide +kernel
private theorem route01 : course false true=true := by decide +kernel
private theorem route10 : course true false=true := by decide +kernel
private theorem route11 : course true true=true := by decide +kernel

theorem valid (a b : Bool) : course a b=true := by
  cases a <;> cases b
  · exact route00
  · exact route01
  · exact route10
  · exact route11

theorem bounds (a b : Bool) :
    1≤base a b ∧ base a b≤12 ∧ 49≤delay a b ∧ arrival a b<763+7*delay a b := by
  cases a <;> cases b <;> decide

end Rule30.Watched.Control.Seven.Edge.Duet.Revise
