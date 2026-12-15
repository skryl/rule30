import Rule30.DoubleRelayDigit

/-!
A register carries the entire varying control digit between rounds.
All starts use one instruction. The branch on X empty chooses an
adjustment to the actual Y quotient. There is no normalization of
that quotient to a multiple of four.
-/
namespace Rule30.Two.RelayRadix
open RelayDigit (Job Label low)

abbrev Digit := Label
def value (a : Digit) := 2*a.1.toNat+a.2.toNat
def stepDigit (a : Digit) : Digit := (a.1 ^^ a.2,!a.2)
def half (b : Bool) (a : Digit) : Digit := (b,a.1)

structure Table where
  write : Digit → Bool → Digit
  accept : Digit → Bool

def apply (h : Table) (b : Bool) (a : Digit) := h.write (half b a) a.2

def compile (h : Table) : RelayDigit.Table where
  jump a e := apply h (a.2 ^^ e) a
  accept := h.accept

theorem compiled (h : Table) (a : Digit) (b : Bool) :
    RelayDigit.advance (compile h) b a=apply h b a := by
  rcases a with ⟨g,c⟩;cases c <;> cases b <;> rfl

inductive PC
  | check (a : Digit)
  | give1 | give2 | give3 | give4
  | pull | push
  | first (v : Digit)
  | second (v : Digit)
  | pay (v : Digit)
  | inc1 | inc2 | inc3
  | dec1 | dec2 | dec3
  | stop | sink
  deriving Repr, DecidableEq

def start := PC.check (false,false)
def enough (v : Digit) : PC := if v.1 && v.2 then .give1 else .check (stepDigit v)
def final (h : Table) (a : Digit) := if h.accept a then PC.stop else PC.sink

def adjust (v a : Digit) : PC :=
  match value a-value v with
  | 1 => .inc1
  | 2 => .inc2
  | _+3 => .inc3
  | 0 => match value v-value a with
    | 0 => start
    | 1 => .dec1
    | 2 => .dec2
    | _+3 => .dec3

def program (h : Table) : PC → Instr PC
  | .check a => .decY (enough a) (final h a)
  | .give1 => .incX .give2
  | .give2 => .incX .give3
  | .give3 => .incX .give4
  | .give4 => .incX .pull
  | .pull => .decY .push (.first (false,false))
  | .push => .incX .pull
  | .first v => .decX (.second v) (adjust v (h.write v false))
  | .second v => .decX (.pay v) (adjust v (h.write v true))
  | .pay v => .incY (.first (stepDigit v))
  | .inc1 => .incY start
  | .inc2 => .incY .inc1
  | .inc3 => .incY .inc2
  | .dec1 => .decY start .sink
  | .dec2 => .decY .dec1 .sink
  | .dec3 => .decY .dec2 .sink
  | .stop => .halt
  | .sink => .decX .sink .sink

def entry (w : Nat) (a : Digit) : Config PC := ⟨start,0,4*w+value a⟩
def emptied (a : Digit) : Config PC := ⟨.check a,0,0⟩
def test (v : Digit) (r : Bool) := if r then PC.second v else PC.first v
def finish (h : Table) (a : Digit) : Config PC := ⟨final h a,0,0⟩

def source : Job → Digit → Config PC
  | .load 0 0,a => emptied a
  | .load 0 (w+1),a => entry (w+1) a
  | .load (x+1) y,a => ⟨.pull,4*(x+1),4*y+value a⟩
  | .pair n u,a => let v := half (low n) a
    ⟨test v a.2,8*(n/2),4*u+value v⟩

def distance (v a : Digit) := value v-value a+(value a-value v)
def amount (v a : Digit) (u : Nat) := 1+distance v a+(if u=0 then value a else 0)

def count (h : Table) : Job → Digit → Nat
  | .load 0 0,_ => 1
  | .load 0 (_+1),_ => 8
  | .load (x+1) 0,a => 2*value a+1+3*value (half (low (x+1)) a)+a.2.toNat
  | .load (_+1) (_+1),_ => 8
  | .pair (_+2) _,_ => 12
  | .pair n u,a => amount (half (low n) a) (apply h (low n) a) u

def perform (h : Table) := Two.step (program h)

def stub (a : Digit) : Table := ⟨fun _ _ => a,fun _ => false⟩

inductive Path (h : Table) (out : Digit) : Config PC → Nat → Config PC → Prop where
  | nil {x} : Path h out x 0 x
  | more {x y n} (active : x.pc≠.stop) (same : perform h x=perform (stub out) x)
      (next : Path h out (perform h x) n y) :
      Path h out x (n+1) y

theorem Path.after {out : Digit} {h : Table} {x y z : Config PC} {n m : Nat}
    (a : Path h out x n y) (b : Path h out y m z) : Path h out x (n+m) z := by
  induction a with
  | nil => rw [Nat.zero_add];exact b
  | more c s _ ih => rw [Nat.succ_add];exact .more c s (ih b)

theorem Path.reach {out : Digit} {h : Table} {x y : Config PC} {n : Nat} (a : Path h out x n y) :
    iterateSource (perform h) x n=y := by
  induction a with
  | nil => rfl
  | more _ _ _ ih => exact ih

def checks (h : Table) (out : Digit) : Config PC → Nat → Config PC → Prop
  | x,0,y => x=y
  | x,n+1,y => x.pc≠.stop ∧ perform h x=perform (stub out) x ∧ checks h out (perform h x) n y

theorem checked {out : Digit} {h : Table} {x y : Config PC} {n : Nat} (a : checks h out x n y) : Path h out x n y := by
  induction n generalizing x with
  | zero => rw [checks] at a;rw [a];exact .nil
  | succ n ih => rw [checks] at a;exact .more a.1 a.2.1 (ih a.2.2)

theorem digit (a : Digit) : value a<4 := by
  rcases a with ⟨g,c⟩;cases g <;> cases c <;> decide

theorem duration (h : Table) (j : Job) (a : Digit) :
    0<count h j a ∧ count h j a≤17 := by
  have f (v r : Digit) (u : Nat) : 0<amount v r u ∧ amount v r u≤7 := by
    have := digit v;have := digit r;unfold amount distance;split <;> omega
  cases j with
  | load x y =>
    cases x <;> cases y <;> rw [count] <;> first | decide | skip
    rename_i x
    have := digit a
    have := digit (half (low (x+1)) a)
    have b : a.2.toNat≤1 := by cases a.2 <;> decide
    omega
  | pair n u =>
    rcases n with _|(_|n)
    · change 0<amount (half (low 0) a) (apply h (low 0) a) u ∧ amount (half (low 0) a) (apply h (low 0) a) u≤17
      have := f (half (low 0) a) (apply h (low 0) a) u;omega
    · change 0<amount (half (low 1) a) (apply h (low 1) a) u ∧ amount (half (low 1) a) (apply h (low 1) a) u≤17
      have := f (half (low 1) a) (apply h (low 1) a) u;omega
    exact (by decide : 0<12 ∧ 12≤17)

end Rule30.Two.RelayRadix
