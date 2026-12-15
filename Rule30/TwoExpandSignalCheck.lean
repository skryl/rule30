import Rule30.TwoExpandSignal

/-! Check three actual commands on the stationary register.
The second unmodified guard appears deep in the western tape. -/
namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

inductive Mode where
  | hold
  | flip
  | set
  deriving DecidableEq, Repr

def gate : Mode → Gate
  | .hold => .hold
  | .flip => .test true
  | .set => .test false

def cmd (a : Mode) : Cmd := ⟨gate a,0⟩

def turnCheck (c : Check) := emit ReturnMemory.turn (prepend join (emit back c))

def leave : Nat → Check → Check
  | 0,c => c
  | i+1,c => emit forward (skipOne (leave i c))

def command (a : Mode) (c : Check) :=
  let g := gate a
  prepend g.front (emit g.script (prepend g.rear (leave 15 (turnCheck c))))

theorem turn_ok {c : Check} (h : Sound c y) : Sound (turnCheck c) (reverseAt y) :=
  emit_ok _ (prepend_ok _ (emit_ok _ h))

theorem leave_ok {c : Check} (h : Sound c y) (k : Nat) :
    Sound (leave k c) (departing y k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact emit_ok _ (skipOne_ok ih)

theorem command_ok {c : Check} (h : Sound c y) (a : Mode) :
    Sound (command a c) ((cmd a).load y) :=
  prepend_ok _ (emit_ok _ (prepend_ok _ (leave_ok (turn_ok h) 15)))

def tape (a b c : Mode) (y : Tape) := (cmd a).load ((cmd b).load ((cmd c).load y))

def check (a b c : Mode) := command a (command b (command c endCheck))

theorem check_ok (a b c : Mode) (y : Tape) : Sound (check a b c) (tape a b c y) :=
  command_ok (command_ok (command_ok (stop y) _) _) _

end Rule30.Two.Expand.Signal
