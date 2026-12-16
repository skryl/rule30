import Rule30.ForwardLoomBobbinAction
import Rule30.ForwardLoomBobbinPop

namespace Rule30.ForwardLoom.Bobbin.Fifo.Cascade
open Action (act below)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

structure Queue where
  phases : Tape
  data : Tape
deriving DecidableEq, Repr

/-- Simultaneous FIFO cursors, separated by one generation each. -/
def stack : Nat → State → Queue
  | 0,_ => ⟨[],[]⟩
  | n+1,s =>
    let z := stack n (turn s)
    ⟨s.write::z.phases,s.ones++z.data⟩

def emit (q : Digit) (a b : Tape) : State :=
  ⟨(send q a).write, b++(send q a).ones⟩

theorem across (q : Digit) (a b : Tape) :
    turn (emit q a b) = emit (send q (a++b)).write (send q a).ones
      (send (send q a).write b).ones := by
  simp only [turn,emit,send.append,pre]

theorem length (n : Nat) (s : State) : (stack n s).phases.length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [stack,List.length_cons,ih]

theorem none (n : Nat) (q : Digit) : (stack n ⟨q,[]⟩).data=[] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih


theorem cut (n : Nat) (q : Digit) (a b : Tape) :
    let s : State := ⟨q,a++b⟩
    let p := (stack (n+1) s).phases
    stack (n+1) (emit q a b) =
      ⟨act a p,b++(stack n (turn s)).data++below a p⟩ := by
  induction n generalizing q a b with
  | zero => simp only [stack,emit,act,below,List.append_nil]
  | succ n ih =>
    let d := send q a
    let e := send d.write b
    have eq : turn ⟨q,a++b⟩ = ⟨e.write,d.ones++e.ones⟩ := send.append _ _ _
    have eq' : turn (emit q a b)=emit e.write d.ones e.ones := across q a b |>.trans
      (by rw [send.append];rfl)
    dsimp only
    rw [stack,eq',ih e.write d.ones e.ones]
    simp only [stack,eq,act,below,emit,d,List.append_assoc]

def tick (s : Queue) : Queue :=
  match s.data with
  | [] => s
  | r::xs => ⟨act [r] s.phases,xs++below [r] s.phases⟩

theorem single (n : Nat) (s : State) : tick (stack (n+1) s)=stack (n+1) (pop s) := by
  rcases s with ⟨q,_|⟨a,b⟩⟩
  · rw [tick,none];rfl
  have h : pop ⟨q,a::b⟩ = emit q [a] b := by
    simp only [pop,emit,send.cons,send.nil,pre,List.append_nil]
  rw [h,cut]
  simp only [tick,stack,List.cons_append,List.nil_append]

end Rule30.ForwardLoom.Bobbin.Fifo.Cascade
