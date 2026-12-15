import Rule30.Simulation

/-!
A source with two independent natural counters. A jump outside the
finite table halts. The prime encoding is only used by the compiler.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Abacus

inductive Op
  | stop
  | inc (right : Bool) (dest : Nat)
  | dec (right : Bool) (onZero positive : Nat)
  deriving DecidableEq

abbrev Program := List Op

structure State where
  pc : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

def fetch (p : Program) (i : Nat) : Op := p[i]?.getD .stop

def Op.run (s : State) : Op → State
  | .stop => s
  | .inc false j => ⟨j,s.a+1,s.b⟩
  | .inc true j => ⟨j,s.a,s.b+1⟩
  | .dec false z t => if s.a=0 then ⟨z,s.a,s.b⟩ else ⟨t,s.a-1,s.b⟩
  | .dec true z t => if s.b=0 then ⟨z,s.a,s.b⟩ else ⟨t,s.a,s.b-1⟩

def step (p : Program) (s : State) := (fetch p s.pc).run s
def stopped (p : Program) (s : State) := fetch p s.pc=.stop

def index (p : Program) (i : Nat) := min i p.length

theorem atIndex (p : Program) (i : Nat) : fetch p (index p i)=fetch p i := by
  unfold index fetch
  rcases Nat.le_total i p.length with h|h
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right h,List.getElem?_eq_none (Nat.le_refl _),List.getElem?_eq_none h]

def amount (s : State) := 2^s.a * 3^s.b

theorem positive (s : State) : 0<amount s :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem odds (b : Nat) : 3^b%2=1 := by
  induction b with
  | zero => decide
  | succ b ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem units (a : Nat) : 2^a%3≠0 := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ];omega

def Op.payload (n : Nat) : Op → Nat
  | .stop => 0
  | .inc false _ => n*2
  | .inc true _ => n*3
  | .dec false _ _ => n/2
  | .dec true _ _ => n/3

def Op.digit (r : Nat) : Op → Nat
  | .stop => 0
  | .inc false _ => 2
  | .inc true _ => 3
  | .dec false _ _ => if r%2=1 then 1 else 0
  | .dec true _ _ => if r%3=2 then 1 else 0

theorem Op.start (o : Op) : o.payload 0=0 := by
  cases o with
  | stop => rfl
  | inc b _ | dec b _ _ => cases b <;> rfl

theorem Op.repeat (o : Op) (n : Nat) :
    o.payload (n+1)=o.payload n+o.digit (n%6) := by
  cases o with
  | stop => rfl
  | inc b _ => cases b <;> simp [payload,digit] <;> omega
  | dec b _ _ => cases b <;> simp [payload,digit] <;> split <;> omega


def Op.branch (r : Nat) : Op → Nat
  | .stop => 0
  | .inc _ j => j
  | .dec false z t => if r%2=0 then t else z
  | .dec true z t => if r%3=0 then t else z

def Op.factor (r : Nat) : Op → Nat
  | .dec false _ _ => if r%2=0 then 1 else 2
  | .dec true _ _ => if r%3=0 then 1 else 3
  | _ => 1

def Op.residual (r : Nat) : Op → Nat
  | .dec false _ _ => r%2
  | .dec true _ _ => r%3
  | _ => 0

def Op.out (o : Op) (n : Nat) :=
  o.payload n * o.factor (n%6) + o.residual (n%6)

theorem leftIncrement (a b : Nat) : 2^(a+1)*3^b=2^a*3^b*2 := by
  rw [Nat.pow_succ,Nat.mul_right_comm]

theorem rightIncrement (a b : Nat) : 2^a*3^(b+1)=2^a*3^b*3 := by
  rw [Nat.pow_succ,Nat.mul_assoc]

theorem Op.correct (o : Op) (s : State) (h : o≠.stop) :
    o.branch (amount s%6)=(o.run s).pc ∧ o.out (amount s)=amount (o.run s) := by
  obtain ⟨i,a,b⟩ := s
  cases o with
  | stop => contradiction
  | inc c j =>
    cases c <;> simp [branch,run,out,payload,factor,residual,amount,
      leftIncrement,rightIncrement]
  | dec c z t =>
    cases c
    · cases a with
      | zero =>
        have u := odds b
        simp [branch,run,out,payload,factor,residual,amount]
        split <;> omega
      | succ a =>
        simp [branch,run,out,payload,factor,residual,amount,leftIncrement]
    · cases b with
      | zero =>
        have u := units a
        simp [branch,run,out,payload,factor,residual,amount]
        split <;> omega
      | succ b =>
        simp [branch,run,out,payload,factor,residual,amount,rightIncrement]

end Rule30.Rotor.Front.Pair.Compass.Abacus
