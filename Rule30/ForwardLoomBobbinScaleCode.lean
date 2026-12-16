import Rule30.ForwardLoomBobbinScale

/-! A finite controller can supply a prescribed sequence of phases to
an operand, then become a chosen continuation. Both are on the same
tape before any sweeps start. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Scale
open Action (act below rep)

def arrival (p : Digit) : Tape → Tape
  | [] => []
  | q::s => p :: arrival q s

def exit (p : Digit) : Tape → Digit
  | [] => p
  | q::s => exit q s

def code (p : Digit) : Tape → Tape → Tape
  | [],z => z
  | q::s,z => Exact.key p ⟨q,code q s z⟩

structure Front (p : Digit) (a s z : Tape) : Prop where
  first : act a (arrival p s)=s
  last : below a (arrival p s)=z

theorem written (p : Digit) (s z : Tape) : Front p (code p s z) s z := by
  induction s generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons q s ih =>
    constructor
    · rw [code,arrival,act,Exact.unlock]
      exact congrArg (List.cons q) (ih q).first
    rw [code,arrival,below,Exact.unlock]
    exact (ih q).last

variable {p : Digit} {a s z u v : Tape}

theorem Front.run (h : Front p a s z) (g : act u s=s) :
    turns ⟨p,a++u⟩ s.length=⟨exit p s,z++below u s⟩ := by
  induction s generalizing p a u with
  | nil =>
    have e : a=z := h.last
    rw [e];rfl
  | cons q s ih =>
    obtain ⟨e,f⟩ := h
    rw [arrival,act,List.cons.injEq] at e
    rw [arrival,below] at f
    rw [act,List.cons.injEq] at g
    have d : turns ⟨p,a++u⟩ 1=⟨q,(send p a).ones++(send q u).ones⟩ := by
      change send p (a++u)=_
      rw [send.append,e.1,pre,g.1]
    rw [List.length_cons,Nat.add_comm,turns.add,d,exit,below]
    exact ih ⟨e.2,f⟩ g.2

theorem many (op : Op) (n : Nat) :
    act (unary (denom op*n)) (route op)=route op ∧
    below (unary (denom op*n)) (route op)=unary (factor op*n) := by
  induction n with
  | zero =>
    change act [] _=_ ∧ below [] _=[]
    constructor
    · exact Action.none _
    cases op <;> rfl
  | succ n ih =>
    have f (k : Nat) : unary (k*(n+1))=unary (k*n)++unary k := by
      rw [Nat.mul_succ,unary,rep.add];rfl
    rw [f,f,Action.append,Action.below.product,ih.1,ih.2,(unit op).1,(unit op).2]
    exact ⟨rfl,rfl⟩

def start (a : Tape) (n : Nat) : State := ⟨4,a++unary n⟩
def loadOp (op : Op) (z : Tape) := code 4 (route op) z

theorem release (op : Op) (p : Digit) : exit p (route op)=4 := by
  cases op <;> rfl

theorem compute (op : Op) (n : Nat) (z : Tape) :
    turns (start (loadOp op z) (denom op*n)) (route op).length=
      start z (factor op*n) := by
  unfold start loadOp
  rw [(written ..).run (many op n).1,(many op n).2,release]

end Rule30.ForwardLoom.Bobbin.Fifo.Scale
