import Rule30.DoubleRelayRadix

/-!
A finite Minsky program. The half-quotient held in X is consumed
in groups of four or twelve while Y receives independently chosen
groups of four or twelve. All branches and arithmetic are ordinary
unit instructions. The rates are the two physical packet bits.
-/
namespace Rule30.Two.RelayMass
open RelayDigit (Job low)
open RelayRadix (Digit spin half value stepDigit)

abbrev tape := RelayRadix.compile spin
def stepDigitOn (b : Bool) (a : Digit) := RelayRadix.apply spin b a
def stride (h : Bool) : Nat := if h then 12 else 4
def credit (h : Bool) : Nat := if h then 6 else 2
def bias (v : Digit) := (if v.1 then credit v.2 else 0)+v.2.toNat
def weight (w : Nat) (a : Digit) := stride a.1*w+value a

inductive PC
  | check (a : Digit)
  | give1 | give2
  | first (v : Digit)
  | second (v : Digit)
  | pay (v : Digit)
  | pull (h : Bool) (a : Digit)
  | take (short h : Bool) (a : Digit) (n : Fin 12)
  | give (h : Bool) (a : Digit) (n : Fin 12)
  | stop | sink
  deriving Repr, DecidableEq

def start := PC.check (false,false)
def enough (v : Digit) : PC := if v.1 && v.2 then .give1 else .check (stepDigit v)
def final (a : Digit) := if spin.accept a then PC.stop else PC.sink
def test (v : Digit) (r : Bool) := if r then PC.second v else PC.first v
def index (n : Nat) : Fin 12 := ⟨n%12,Nat.mod_lt _ (by decide)⟩
def giving (h : Bool) (a : Digit) : Nat → PC
  | 0 => .pull h a
  | n+1 => .give h a (index n)
def award (short : Bool) (a : Digit) := if short then value a else stride a.1
def taking (short h : Bool) (a : Digit) : Nat → PC
  | 0 => giving h a (award short a)
  | n+1 => .take short h a (index n)
def beginReturn (v : Digit) (r : Bool) :=
  taking true v.2 (spin.write v r) (bias v)

def program : PC → Instr PC
  | .check a => .decY (enough a) (final a)
  | .give1 => .incX .give2
  | .give2 => .incX (.first (true,false))
  | .first v => .decY (.second v) (beginReturn v false)
  | .second v => .decY (.pay v) (beginReturn v true)
  | .pay v => .incX (.first (stepDigit v))
  | .pull h a => .decX (taking false h a (stride h-1)) start
  | .take f h a n => .decX (taking f h a n.val) .sink
  | .give h a n => .incY (giving h a n.val)
  | .stop => .halt
  | .sink => .decX .sink .sink

def entry (w : Nat) (a : Digit) : Config PC := ⟨start,0,weight w a⟩
def emptied (a : Digit) : Config PC := ⟨.check a,0,0⟩
def finish (a : Digit) : Config PC := ⟨final a,0,0⟩
def donor (w : Nat) (a : Digit) := credit a.1*w+a.1.toNat
def tested (w : Nat) (a : Digit) : Config PC :=
  ⟨test (half (low w) a) a.2,donor w a,0⟩
def ledger (n u : Nat) (a : Digit) : Config PC :=
  let r := stepDigitOn (low n) a
  ⟨.pull a.1 r,stride a.1*(n/2),weight u r⟩
def loading (x y : Nat) (a : Digit) : Config PC :=
  ⟨if x=0 then start else .first (low x,false),credit a.1*x,weight y a⟩

def source : Job → Digit → Config PC
  | .load 0 0,a => emptied a
  | .load (x+1) 0,a => tested (x+1) a
  | .load x (y+1),a => loading x (y+1) a
  | .pair n u,a => ledger n u a

def residual (a : Digit) := 3*a.1.toNat+a.2.toNat
def settle (w : Nat) (a : Digit) := 1+bias (half (low w) a)+value (stepDigitOn (low w) a)
def count : Job → Digit → Nat
  | .load 0 0,_ => 1
  | .load (x+1) 0,a => settle (x+1) a
  | .load _ (y+1),a => 3*credit a.1+(if y=0 then residual a else 0)
  | .pair (_+2) _,a => stride a.1+stride a.2
  | .pair n u,a => 1+(if u=0 then value (stepDigitOn (low n) a) else 0)

def perform := Two.step program

inductive Path : Config PC → Nat → Config PC → Prop where
  | nil {x} : Path x 0 x
  | more {x y n} (active : x.pc≠.stop) (next : Path (perform x) n y) : Path x (n+1) y

theorem Path.after {x y z : Config PC} {n m : Nat} (a : Path x n y) (b : Path y m z) :
    Path x (n+m) z := by
  induction a with
  | nil => rw [Nat.zero_add];exact b
  | more c _ ih => rw [Nat.succ_add];exact .more c (ih b)

theorem Path.reach {x y : Config PC} {n : Nat} (a : Path x n y) : iterateSource perform x n=y := by
  induction a with
  | nil => rfl
  | more _ _ ih => exact ih

def checks : Config PC → Nat → Config PC → Prop
  | x,0,y => x=y
  | x,n+1,y => x.pc≠.stop ∧ checks (perform x) n y

theorem checked {x y : Config PC} {n : Nat} (a : checks x n y) : Path x n y := by
  induction n generalizing x with
  | zero => rw [checks] at a;rw [a];exact .nil
  | succ n ih => rw [checks] at a;exact .more a.1 (ih a.2)

theorem width (h : Bool) : 0<stride h ∧ stride h≤12 ∧ 0<credit h ∧ credit h≤6 := by
  cases h <;> decide

theorem small (v : Digit) : bias v≤7 := by
  rcases v with ⟨g,c⟩;cases g <;> cases c <;> decide

theorem duration (j : Job) (a : Digit) : 0<count j a ∧ count j a≤24 := by
  have := width a.1
  have := width a.2
  cases j with
  | load x y =>
    cases y with
    | zero =>
      cases x with
      | zero => rw [count];decide
      | succ x =>
        have := small (half (low (x+1)) a)
        have := RelayRadix.digit (stepDigitOn (low (x+1)) a)
        rw [count,settle];omega
    | succ y =>
      have r : residual a≤4 := by rcases a with ⟨g,c⟩;cases g <;> cases c <;> decide
      cases x <;> rw [count] <;> split <;> omega
  | pair n u =>
    have g (n : Nat) : value (stepDigitOn (low n) a)<4 := RelayRadix.digit _
    rcases n with _|(_|n)
    · have := g 0;simp [count];split <;> omega
    · have := g 1;simp [count];split <;> omega
    rw [count];omega

end Rule30.Two.RelayMass
