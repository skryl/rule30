import Rule30.TwoNineAlarmCode
import Rule30.TwoNineArithmetic

/-! One fixed physical detector after any list of two-trit instructions.
The list and predicate determine the common command tape. -/
namespace Rule30.Two.Feedback.Nine.Alarm
open Rotor.Front.Pair.Compass.DoubleTape
set_option Elab.async false

abbrev Program := List Pair.Instr

def program : Program → Device
  | [] => Device.skip
  | u::w => u.device.seq (program w)

def execute : Program → Trit → Trit → Trit × Trit
  | [],x,y => (x,y)
  | u::w,x,y => execute w (u.step x y).1 (u.step x y).2

def predicate (f : Trit → Trit → Bool) (s : State) :=
  f (low (Port.unpack s)) (high (Port.unpack s))

theorem cost (p : Program) : (program p).cost=43*p.length := by
  induction p with
  | nil => rfl
  | cons u w ih => rw [program,Device.cost_seq,Pair.Instr.cost,ih,List.length_cons];omega

theorem time (p : Program) : ticks (program p)=325+559*p.length := by
  rw [ticks,turns,cost];omega

theorem output (p : Program) (x y : Trit) :
    result (program p) x y=Port.state (execute p x y).1 (execute p x y).2 := by
  induction p generalizing x y with
  | nil => rfl
  | cons u w ih =>
    rw [result,program,Device.apply_seq,Pair.Instr.action,execute]
    exact ih _ _

theorem program_first (p : Program) (f : Trit → Trit → Bool) (x y : Trit) (t : Nat) :
    Remote.Beat.firstAt
      (Remote.Beat.six ((encoder (program p) (predicate f)).row (Port.pairBits x y))) t ↔
      t=date (program p)-31 ∧ f (execute p x y).1 (execute p x y).2=true := by
  rw [issue,output,predicate,Port.recover,low_pair,high_pair]

theorem program_accepts (p : Program) (f : Trit → Trit → Bool) (x y : Trit) :
    (∃ t,Remote.Beat.six ((encoder (program p) (predicate f)).row (Port.pairBits x y)) t) ↔
      f (execute p x y).1 (execute p x y).2=true := by
  rw [encoded,temporal,output,predicate,Port.recover,low_pair,high_pair]

theorem both_zero (p : Program) (x y : Trit) :
    (∃ t,Remote.Beat.six ((encoder (program p)
      (predicate fun a b => decide (a=0 ∧ b=0))).row (Port.pairBits x y)) t) ↔
      execute p x y=(0,0) := by
  rw [program_accepts,decide_eq_true_eq,←Prod.mk.injEq]

end Rule30.Two.Feedback.Nine.Alarm
