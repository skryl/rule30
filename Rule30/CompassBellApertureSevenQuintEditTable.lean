import Rule30.CompassBellApertureSevenQuintLaunch

/-!
The natural control switches from XOR to implication when the third
literal is high. In the XOR setting a change to that generated cell
alone can force the fifth read state in all four contexts.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quint

def signal (a b z : Bool) := if z then (!a || b) else (a ^^ b)

def current (N : Nat) (a b z : Bool) (m : Nat) :=
  Motion.result (portion 0 443) (capture (flight N a b z) (m+443))

def intervene (N : Nat) (s : Row) := flip (run s 443) (site N)
def reset (N : Nat) (a b : Bool) := run (intervene N (flight N a b false)) 5

def due (N : Nat) (a b : Bool) : Nat :=
  (if a then if b then 392 else 378 else if b then 1295 else 392)+70*N

def count (a b : Bool) := (due 14 a b-448)/7

def filtered (N : Nat) (a b : Bool) (m : Nat) :=
  Motion.result (portion 443 5) (current N a b false (m+5) ^^^ 2^(15*N-82))

def course (a b : Bool) :=
  journey (count a b) (filtered 14 a b (38+7*count a b))

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private theorem go00 : course false false=true := by decide +kernel
private theorem go01 : course false true=true := by decide +kernel
private theorem go10 : course true false=true := by decide +kernel
private theorem go11 : course true true=true := by decide +kernel

theorem validCourse (a b : Bool) : course a b=true := by
  cases a <;> cases b
  · exact go00
  · exact go01
  · exact go10
  · exact go11

theorem measured (a b z : Bool) :
    (current 22 a b z 330).testBit 248=signal a b z := by
  cases a <;> cases b <;> cases z <;> decide +kernel

end Rule30.Watched.Control.Seven.Edge.Quint
