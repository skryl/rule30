import Rule30.Simulation

/-!
Ordinary two-counter programs. The nonzero exit decrements the
tested register, and the zero exit leaves it alone. One step is
one instruction, including either exit of a test. A finite type of
labels gives a finite control table.
-/
namespace Rule30.Two

inductive Instr (Q : Type) where
  | incX (next : Q)
  | incY (next : Q)
  | decX (nz z : Q)
  | decY (nz z : Q)
  | halt
  deriving DecidableEq, Repr

structure Config (Q : Type) where
  pc : Q
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

variable {Q : Type}

def step (p : Q → Instr Q) (s : Config Q) : Config Q :=
  match p s.pc with
  | .incX q => ⟨q,s.x+1,s.y⟩
  | .incY q => ⟨q,s.x,s.y+1⟩
  | .decX n z => if s.x=0 then ⟨z,s.x,s.y⟩ else ⟨n,s.x-1,s.y⟩
  | .decY n z => if s.y=0 then ⟨z,s.x,s.y⟩ else ⟨n,s.x,s.y-1⟩
  | .halt => s

def stopped (p : Q → Instr Q) (s : Config Q) := p s.pc=.halt

theorem fixed {p : Q → Instr Q} {s : Config Q} (h : stopped p s) (n : Nat) :
    iterateSource (step p) s n=s := by
  unfold stopped at h
  induction n with
  | zero => rfl
  | succ n ih => rwa [iterateSource,step,h]

/-- A fixed detector simulation can use any positive number of ticks
per instruction. Counter readout and encoding are separate obligations. -/
abbrev Realizes (p : Q → Instr Q) (d : Detector) := Simulation (step p) (stopped p) d

end Rule30.Two
