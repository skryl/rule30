import Rule30.DrainTerminal

/-!
Five letters suffice. Two are queue data. One is a pending mark.
The two clock letters keep the length budget and its active subset.
There are three sweeps per phase of the source program.
-/
namespace Rule30.Drain
open Plan (Target)

inductive Token
  | bit (b : Bool)
  | warn
  | clock (active : Bool)
  deriving DecidableEq

inductive Job
  | compute
  | check
  | timer

def letters : Codec Token where
  count := 5
  index
    | .bit b => b.toNat
    | .warn => 2
    | .clock b => b.toNat+3
  name
    | 0 => .bit false
    | 1 => .bit true
    | 2 => .warn
    | 3 => .clock false
    | _ => .clock true
  below := by
    intro t
    cases t with
    | bit b | clock b => cases b <;> decide
    | warn => decide
  recover := by
    intro t
    cases t with
    | bit b | clock b => cases b <;> rfl
    | warn => rfl

def Job.toNat : Job → Nat
  | .compute => 0
  | .check => 1
  | .timer => 2

def Job.decode : Nat → Job
  | 0 => .compute
  | 1 => .check
  | _ => .timer

abbrev Tape := List Token
abbrev Control (p : Target) := Job × p.Phase

variable (p : Target)

def slot (n : Nat) : p.Phase := ⟨n%p.prog.size,Nat.mod_lt _ p.prog.positive⟩

def controls : Codec (Control p) where
  count := 3*p.prog.size
  index c := c.2.val*3+c.1.toNat
  name i := (Job.decode (i%3),slot p (i/3))
  below := by
    rintro ⟨j,i⟩
    have := i.isLt
    cases j <;> simp only [Job.toNat] <;> omega
  recover := by
    rintro ⟨j,i⟩
    have l : j.toNat<3 := by cases j <;> decide
    obtain ⟨a,b⟩ := Machine.decompose i.val 3 j.toNat l
    simp only [a,b]
    have s : slot p i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [s]
    cases j <;> rfl

def bits (v : Tape) : Word :=
  v.filterMap fun a => match a with
  | .bit b => some b
  | _ => none

def Token.alarm : Token → Nat
  | .warn => 1
  | _ => 0

def Token.active : Token → Nat
  | .clock true => 1
  | _ => 0

def Token.budget : Token → Nat
  | .clock _ => 1
  | _ => 0

def Token.data : Token → Nat
  | .bit _ => 1
  | _ => 0

def sum (f : Token → Nat) : Tape → Nat
  | [] => 0
  | a::v => f a + sum f v

abbrev marks := sum Token.alarm
abbrev active := sum Token.active
abbrev clocks := sum Token.budget

def power (n : Nat) := if n≤1 then 0 else (n-1).log2+1
def capacity (n : Nat) := 2^power n

theorem enough (n : Nat) : n≤capacity n := by
  unfold capacity power
  split
  · simpa using (by assumption : n≤1)
  have h : n-1<(2:Nat)^((n-1).log2+1) := Nat.lt_log2_self
  omega

theorem sum_join (f : Token → Nat) (x y : Tape) :
    sum f (x++y)=sum f x+sum f y := by
  induction x <;> simp [sum, *, Nat.add_assoc]

theorem sum_copies (f : Token → Nat) (a : Token) (n : Nat) :
    sum f (List.replicate n a)=n*f a := by
  induction n <;> simp [sum,List.replicate_succ, *, Nat.succ_mul,Nat.add_comm]

end Rule30.Drain
