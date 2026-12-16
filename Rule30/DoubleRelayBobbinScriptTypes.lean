import Rule30.TwoMachine

/-! A fixed finite control with three arbitrarily large counters and
one read-only binary program tape. The rewind is an internal command. -/
namespace Rule30.DoubleRelay.Bobbin.Script
set_option Elab.async false

inductive Axis where
  | X | Y | Z
  deriving DecidableEq, Repr

inductive Instr (Q : Type) where
  | read (bit1 bit0 : Q)
  | rewind (next : Q)
  | inc (a : Axis) (next : Q)
  | dec (a : Axis) (nz z : Q)
  | halt
  deriving DecidableEq, Repr

structure Config (Q : Type) where
  pc : Q
  x : Nat
  y : Nat
  z : Nat
  tape : List Bool
  deriving DecidableEq, Repr

abbrev Program (Q : Type) := Q → Instr Q
variable {Q : Type}

def value (a : Axis) (s : Config Q) :=
  match a with
  | .X => s.x
  | .Y => s.y
  | .Z => s.z

def set (a : Axis) (s : Config Q) (q : Q) (n : Nat) :=
  match a with
  | .X => {s with pc:=q,x:=n}
  | .Y => {s with pc:=q,y:=n}
  | .Z => {s with pc:=q,z:=n}

def step (p : Program Q) (bs : List Bool) (s : Config Q) : Config Q :=
  match p s.pc with
  | .read a b => {s with pc:=if s.tape.headD false then a else b, tape:=s.tape.tail}
  | .rewind q => {s with pc:=q,tape:=bs}
  | .inc a q => set a s q (value a s+1)
  | .dec a q r =>
    if value a s=0 then {s with pc:=r} else set a s q (value a s-1)
  | .halt => s

def stopped (p : Program Q) (s : Config Q) := p s.pc=.halt

end Rule30.DoubleRelay.Bobbin.Script
