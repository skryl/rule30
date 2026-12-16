import Rule30.ForwardLoomBobbinScalePop

/-! Finite branching programs over an unbounded register. A leaf can
hand the register to an arbitrary prefix, or discard it and start a
specified five-rule FIFO. Every internal instruction is consumed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Scale
open Action (act below rep)

def erase : Tape := [3,4,4,4,4,4,4,4,3,4,3,4,4,4,2,3,0,2,2,2,4,2,3,4,4,4,4,4,4,4,4,4,4,4,1,3,4]

theorem eraseOne : act [4] erase=erase ∧ below [4] erase=[] := by
  apply pass.sound
  decide +kernel

def clear (s : State) := code 4 erase (Exact.key 4 s)

theorem reset (s : State) (n : Nat) : turns (start (clear s) n) 38=s := by
  have c := copies eraseOne n
  have e : rep [] n=[] := by
    clear c
    induction n with
    | zero => rfl
    | succ n ih => rw [rep,ih];rfl
  rw [show 38=erase.length+1 by rfl,turns.add,start,clear,unary,(written ..).run c.1,c.2,e,
    List.append_nil,show exit 4 erase=4 by rfl]
  exact Exact.unlock _ _

def size (n : Nat) := 2*5^n

theorem size.succ (n : Nat) : size (n+1)=5*size n := by
  rw [size,size,Nat.pow_succ,Nat.mul_left_comm 5,Nat.mul_comm 5]

def push (a : Tape) := loadOp .push a

theorem upwards (a : Tape) (n : Nat) :
    turns (start (push a) (size n)) 36=start a (size (n+1)) := by
  have h := compute .push (size n) a
  rw [show denom .push=1 by rfl,Nat.one_mul] at h
  rw [size.succ]
  exact h

inductive Plan where
  | keep (a : Tape)
  | restart (s : State)
  | inc (next : Plan)
  | test (nonzero zero : Plan)
deriving Repr

def compile : Plan → Tape
  | .keep a => a
  | .restart s => clear s
  | .inc t => push (compile t)
  | .test t u => pop (compile t) (start (compile u) 2)

def eval : Plan → Nat → State
  | .keep a,n => start a (size n)
  | .restart s,_ => s
  | .inc t,n => eval t (n+1)
  | .test _ u,0 => eval u 0
  | .test t _,n+1 => eval t n

def sweeps : Plan → Nat → Nat
  | .keep _,_ => 0
  | .restart _,_ => 38
  | .inc t,n => 36+sweeps t (n+1)
  | .test _ u,0 => 35+sweeps u 0
  | .test t _,n+1 => 35+sweeps t n

theorem executes (t : Plan) (n : Nat) :
    turns (start (compile t) (size n)) (sweeps t n)=eval t n := by
  induction t generalizing n with
  | keep => rfl
  | restart => exact reset _ _
  | inc t ih => rw [compile,sweeps,eval,turns.add,upwards,ih]
  | test t u ih jh =>
    cases n with
    | zero =>
      rw [compile,sweeps,eval,turns.add,show size 0=2 by rfl,zero]
      exact jh 0
    | succ n =>
      rw [compile,sweeps,eval,turns.add,size.succ,positive,ih]

end Rule30.ForwardLoom.Bobbin.Fifo.Scale
