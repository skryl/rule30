import Rule30.CompassBellApertureSevenTorchControl

/-!
The two physical inputs of a command specify the desired output
at each possible state. All four commands occupy the same interval
and take the same time. The state comes from the incoming front.
-/
namespace Rule30.Watched.Control.Seven.Edge.Twist

abbrev Command := Bool × Bool
def next (g : Command) (b : Bool) := if b then g.2 else g.1
def glyph : Command → Nat
  | (false,false) => 0x30c935de
  | (false,true) => 0x2bc7d974
  | (true,false) => 0x076035de
  | (true,true) => 0x1a63fc80

theorem labels (g : Command) :
    (glyph g).testBit 21=g.1 ∧ (glyph g).testBit 27=g.2 := by rcases g with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel

def lag (b : Bool) := if b then 6 else 2
def beginPhase (b : Bool) := 10-lag b
def half (b : Bool) (x : Nat) := Motion.result (tour (beginPhase b)) (extend x)
def settled : Command → Bool → Nat
  | (false,true),b => if b then 4 else 3
  | (true,true),b => if b then 3 else 4
  | _,b => if b then 3 else 2
def cutoff : Command → Nat
  | (false,false) => 8
  | (false,true) => 22
  | (true,false) => 12
  | (true,true) => 15

def wait (g : Command) (b : Bool) := 10*settled g b-10+lag (next g b)
def prepare (b : Bool) := Motion.Op.push 15 brick :: tour (beginPhase b)
def write (g : Command) (b : Bool) :=
  Motion.Op.push 30 (glyph g) :: List.replicate (settled g b-2) (.push 15 brick)
def program (g : Command) (b : Bool) :=
  prepare b ++ (write g b ++ tour (wait g b))
def verify (g : Command) (b : Bool) :=
  Motion.check (cutoff g) 38 (fleet.contains ·) (program g b) ⟨38,fleet⟩

set_option maxHeartbeats 200000000
set_option maxRecDepth 30000

theorem checked (g : Command) (b : Bool) : verify g b=true := by
  rcases g with ⟨p,q⟩
  cases p <;> cases q <;> cases b <;> decide +kernel

end Rule30.Watched.Control.Seven.Edge.Twist
