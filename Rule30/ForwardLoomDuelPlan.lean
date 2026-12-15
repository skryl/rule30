import Rule30.ForwardLoomDuelRead

/-! The eastern and western distances use independent counts plus
a common length budget and polarity. Age is supplied by the
literal launch formula, using the explicit post-write tape. -/
namespace Rule30.SparseTag.Duel
open Rotor.Front.Pair.Compass.Queue (launch)
open ForwardLoom.Duel (Layout Enough pin finish Accept)
open ForwardLoom.Toggle (mark)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (seed elapsed)

def budget (N : Nat) := Rotor.Front.Pair.Compass.Queue.Flare.Couple.maximum target N (deadline N+3)
def address (N : Nat) := 3*(N+3)
def sense (N : Nat) :=
  Rotor.Front.Pair.Compass.Queue.Flare.Focus.sense (seed program) (address N)
def arm (N a : Nat) := 2*(budget N+a)+(sense N).toNat

def make (N m n : Nat) (b : Bool) : Layout program where
  east := arm N m
  west := arm N n
  age := launch (address N) (payload m n b)-launch 0 (raw m n b)
  address := address N

def pick (w : Bits) := make w.length (leftCount w) (rightCount w) (flag w)
def code := Layout.code pick
def plan (m n : Nat) (b : Bool) := make (size m n) m n b
def start (m n : Nat) (b : Bool) := code.row (raw m n b)
def clock (m n : Nat) (b : Bool) := (plan m n b).desk (launch 0 (raw m n b))

variable (m n : Nat) (b : Bool)

theorem chosen : pick (raw m n b)=plan m n b := by
  rw [pick,length,leftValue,rightValue,flagValue];rfl

theorem installed : start m n b=(plan m n b).start (launch 0 (raw m n b)) := by
  rw [start,code,Layout.encoded,chosen]

theorem literal : start m n b=(clock m n b).x := by
  rw [start,code,Layout.installed,chosen];rfl

theorem loaded : (clock m n b).Loaded program := (plan m n b).loaded _

theorem age : (plan m n b).age=elapsed program (raw m n b) (index m n) := by
  rw [elapsed,generated];rfl

theorem timed : (plan m n b).ticks=
    Rotor.Front.Pair.Compass.Queue.Flare.Couple.stamp target (raw m n b) (index m n) := by
  rw [Layout.ticks,age];rfl

theorem arrival :
    launch 0 (raw m n b)+(plan m n b).age=launch (plan m n b).address (payload m n b) := by
  have e := (Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.reaches (valid m n b)).2
  rw [generated] at e
  rw [age]
  exact e

theorem bound : (plan m n b).ticks≤budget (size m n) := by
  rw [timed,budget,←length m n b]
  exact Rotor.Front.Pair.Compass.Queue.Flare.Couple.bounded _ _ _ _
    (by rw [length];dsimp [index,deadline];omega)

theorem enough : Enough (plan m n b).east (plan m n b).ticks := by
  have h := bound m n b
  change 32*(plan m n b).ticks≤143*arm (size m n) m
  unfold arm
  omega

theorem separate (N m n : Nat) : arm N m=arm N n ↔ m=n := by
  unfold arm
  omega

theorem polarity (N m : Nat) : mark (arm N m)=sense N := by
  unfold arm mark
  cases sense N <;> simp <;> omega

theorem test (z : Bool) :
    Accept (plan m n b).east (plan m n b).west (!z) ↔ m≠n ∨ z=(plan m n b).sense := by
  change (arm (size m n) m≠arm (size m n) n ∨ ((!z) ^^ mark (arm (size m n) m))=true) ↔
    m≠n ∨ z=sense (size m n)
  rw [ne_eq,separate,polarity]
  cases z <;> cases sense (size m n) <;> simp

end Rule30.SparseTag.Duel
