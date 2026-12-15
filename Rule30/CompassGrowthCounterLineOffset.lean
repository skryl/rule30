import Rule30.CompassGrowthCounterLineCode

/-!
An operation schedule has a pair of input-independent saturating
offsets at each time. A zero flag is one comparison of one initial
register with a constant, optionally disabled by a positive credit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line

structure Offset where
  debit : Nat
  credit : Nat
  deriving DecidableEq

namespace Offset
variable (a : Offset)

def get (x : Nat) := x-a.debit+a.credit

def inc := Offset.mk a.debit (a.credit+1)
def dec := Offset.mk (a.debit+(1-a.credit)) (a.credit-1)

theorem add (x : Nat) : a.inc.get x=a.get x+1 := by unfold inc get;simp [Nat.add_assoc]
theorem sub (x : Nat) : a.dec.get x=a.get x-1 := by simp [dec,get];omega

def flag (x : Nat) := decide (a.credit=0 ∧ x≤a.debit)

theorem zero (x : Nat) : a.flag x=decide (a.get x=0) := by
  rw [flag]
  apply decide_eq_decide.mpr
  unfold get
  omega

def repeatAt (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => a.get (repeatAt x n)

theorem grows (h : a.debit<a.credit) (x n : Nat) : n≤a.repeatAt x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [repeatAt,get]
    omega

theorem shrinks (h : a.credit≤a.debit) (x n : Nat) :
    a.repeatAt x n=a.repeatAt x (n+1) ∨ a.repeatAt x n+n≤x := by
  induction n with
  | zero => exact .inr (by rw [repeatAt];omega)
  | succ n ih =>
    rcases ih with g|g
    · left
      rw [repeatAt,repeatAt,repeatAt]
      exact congrArg a.get g
    rw [repeatAt,repeatAt,repeatAt]
    unfold get
    omega

theorem stable (x n : Nat) (h : x<n) :
    a.repeatAt x n=a.repeatAt x (n+1) ∨ n≤a.repeatAt x n := by
  by_cases e : a.debit<a.credit
  · exact .inr (a.grows e x n)
  have f := a.shrinks (by omega) x n
  omega

end Offset

inductive Op where
  | incX | incY | decX | decY
  deriving DecidableEq, Repr

structure Money where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

structure Pairing where
  x : Offset
  y : Offset
  deriving DecidableEq

def Op.act (p : Op) (m : Money) : Money :=
  match p with
  | .incX => ⟨m.x+1,m.y⟩
  | .incY => ⟨m.x,m.y+1⟩
  | .decX => ⟨m.x-1,m.y⟩
  | .decY => ⟨m.x,m.y-1⟩

def Op.flag (p : Op) (m : Money) : Bool :=
  match p with
  | .incX | .incY => false
  | .decX => decide (m.x=0)
  | .decY => decide (m.y=0)

namespace Pairing

def beginAt : Pairing := ⟨⟨0,0⟩,⟨0,0⟩⟩
def get (s : Pairing) (m : Money) : Money := ⟨s.x.get m.x,s.y.get m.y⟩

def proceed (s : Pairing) : Op → Pairing
  | .incX => ⟨s.x.inc,s.y⟩
  | .incY => ⟨s.x,s.y.inc⟩
  | .decX => ⟨s.x.dec,s.y⟩
  | .decY => ⟨s.x,s.y.dec⟩

def flag (s : Pairing) (m : Money) : Op → Bool
  | .incX | .incY => false
  | .decX => s.x.flag m.x
  | .decY => s.y.flag m.y

theorem value (s : Pairing) (m : Money) (p : Op) :
    (s.proceed p).get m=p.act (s.get m) := by
  cases p <;> simp [proceed,get,Op.act,Offset.add,Offset.sub]

theorem test (s : Pairing) (m : Money) (p : Op) :
    s.flag m p=p.flag (s.get m) := by
  cases p <;> simp [flag,get,Op.flag,Offset.zero]

end Pairing

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
