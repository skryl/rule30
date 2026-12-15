import Rule30.TwoMachine

/-!
A single unbounded natural with finite control. One instruction tests
divisibility by D. On success replace n by (n/D)*A and take the yes
exit, on failure keep n and take the no exit. Both constants are
positive and can vary freely from instruction to instruction.

The implementation uses only ordinary two-counter instructions.
X carries the input. Y is scratch space and must end empty.
-/
namespace Rule30.Two.Quotient
variable {Q : Type}

structure Order (Q : Type) where
  /-- Store D-1 and A-1 so a zero divisor or multiplier is impossible. -/
  d : Nat
  a : Nat
  yes : Q
  no : Q
  deriving DecidableEq, Repr

abbrev Program (Q : Type) := Q → Option (Order Q)
abbrev State (Q : Type) := Q × Nat

def Order.rate (u : Order Q) (ok : Bool) := if ok then u.a else u.d
def Order.exit (u : Order Q) (ok : Bool) := if ok then u.yes else u.no
def Order.accept (u : Order Q) (n : Nat) := decide (n%(u.d+1)=0)
def Order.eval (u : Order Q) (n : Nat) : State Q :=
  if u.accept n then (u.yes,(u.a+1)*(n/(u.d+1))) else (u.no,n)

def next (p : Program Q) (s : State Q) := match p s.1 with
  | none => s
  | some u => u.eval s.2

def done (p : Program Q) (s : State Q) := p s.1=none

inductive Site (Q : Type) where
  | read (q : Q) (r : Nat)
  | save (q : Q)
  | pay (q : Q) (ok : Bool) (i : Nat)
  | take (q : Q) (ok : Bool)
  deriving DecidableEq, Repr

def credit (q : Q) (ok : Bool) : Nat → Site Q
  | 0 => .take q ok
  | i+1 => .pay q ok i

def scan (q : Q) (u : Order Q) (r : Nat) : Instr (Site Q) :=
  .decX (if r=u.d then .save q else .read q (r+1)) (credit q (decide (r=0)) r)

def code (p : Program Q) : Site Q → Instr (Site Q)
  | .read q r => match p q with
    | none => .halt
    | some u => scan q u r
  | .save q => .incY (.read q 0)
  | .pay q b i => .incX (credit q b i)
  | .take q b => match p q with
    | none => .halt
    | some u => .decY (.pay q b (u.rate b)) (.read (u.exit b) 0)

def start (s : State Q) : Config (Site Q) := ⟨.read s.1 0,s.2,0⟩

theorem stop (p : Program Q) (s : State Q) : stopped (code p) (start s) ↔ done p s := by
  simp only [stopped,code,start,done]
  cases p s.1 <;> simp [scan]

def Runs (p : Program Q) (s : Config (Site Q)) (n : Nat) (v : Config (Site Q)) :=
  iterateSource (step (code p)) s n=v

theorem compose {C : Type} (f : C → C) (s : C) (a b : Nat) :
    iterateSource f s (a+b)=iterateSource f (iterateSource f s a) b := by
  induction a generalizing s with
  | zero => simp [iterateSource]
  | succ a ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

variable {p : Program Q} {s v w : Config (Site Q)} {a b : Nat}

theorem Runs.then (h : Runs p s a v) (g : Runs p v b w) : Runs p s (a+b) w := by
  unfold Runs at *
  rwa [compose,h]

theorem one (p : Program Q) (s : Config (Site Q)) :
    Runs p s 1 (step (code p) s) := rfl

end Rule30.Two.Quotient
