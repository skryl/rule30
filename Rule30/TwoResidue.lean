import Rule30.TwoPrimeSimulation

/-!
A single natural number and a fixed remainder table. An input D*k+r
selects row r. A nonhalting row (A,B) maps this to A*k+B.
For a two-counter program with M labels use D=6*M. The remainder
provides both the active label and the lowest base-six digit.
The table requires no other state.
-/
namespace Rule30.Two.Residue
open Ray (Label Table State)

structure Line where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def Line.eval (e : Line) (k : Nat) := e.a*k+e.b

structure Machine where
  d : Nat
  pos : 0<d
  rows : Fin d → Option Line

def Machine.lookup (p : Machine) (n : Nat) :=
  p.rows ⟨n%p.d,Nat.mod_lt _ p.pos⟩

def Machine.next (p : Machine) (n : Nat) := match p.lookup n with
  | none => n
  | some e => e.eval (n/p.d)

def Machine.done (p : Machine) (n : Nat) := p.lookup n=none

variable {m : Nat}

def write (q : Label m) (n : Nat) := q.val+(m+1)*n
def read (m z : Nat) : Label m := ⟨z%(m+1),Nat.mod_lt _ (by omega)⟩
def radix (m : Nat) := (m+1)*6

def encode (c : State m) := write c.pc (Prime.pack c.x c.y)

def line (q : Label m) (a b : Nat) : Line := ⟨(m+1)*a,write q b⟩

def order (r : Nat) : Instr (Label m) → Option Line
  | .incX q => some (line q 12 (2*r))
  | .incY q => some (line q 18 (3*r))
  | .decX n z =>
    if r%2=0 then some (line n 3 (r/2)) else some (line z 6 r)
  | .decY n z =>
    if r%3=0 then some (line n 2 (r/3)) else some (line z 6 r)
  | .halt => none

def compile (p : Table m) : Machine where
  d := radix m
  pos := by unfold radix;omega
  rows i := order (i.val/(m+1)) (p (read m i.val))

theorem fields (q : Label m) (n : Nat) :
    read m (write q n)=q ∧ write q n/(m+1)=n := by
  have l := q.isLt
  constructor
  · apply Fin.ext
    simp [read,write,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  rw [write,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt l,Nat.zero_add]

theorem fit (q : Label m) {a r : Nat} (b : r<a) : write q r<(m+1)*a := by
  have u := Nat.mul_le_mul_left (m+1) b
  rw [Nat.mul_succ] at u
  have := q.isLt
  unfold write
  omega

theorem split (q : Label m) (n : Nat) :
    write q n%radix m=write q (n%6) ∧ write q n/radix m=n/6 := by
  have e : write q n=write q (n%6)+radix m*(n/6) := by
    rw [write,write,radix,Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add,Nat.mod_add_div]
  have l : write q (n%6)<radix m := fit q (Nat.mod_lt _ (by decide))
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ (by unfold radix;omega),Nat.div_eq_of_lt l,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem raw (p : Table m) (q : Label m) (n : Nat) :
    (compile p).lookup (write q n)=order (n%6) (p q) := by
  simp only [Machine.lookup,compile,(split q n).1,(fields q (n%6)).1,(fields q (n%6)).2]

theorem replace (q : Label m) (a b k : Nat) :
    (line q a b).eval k=write q (a*k+b) := by
  simp only [Line.eval,line,write,Nat.mul_add,Nat.mul_assoc]
  omega

theorem injective {c v : State m} (e : encode c=encode v) : c=v := by
  have a := congrArg (read m) e
  have b := congrArg (fun i => i/(m+1)) e
  simp only [encode,(fields _ _).1] at a
  simp only [encode,(fields _ _).2] at b
  obtain ⟨x,y⟩ := Prime.factors b
  cases c;cases v;simp_all

end Rule30.Two.Residue
