import Rule30.DoubleRelayJointClock

/-!
A literal instruction trace. The instruction boundaries are one and
255 physical ticks apart. At those dates three cells distinguish the
test and its two exits. The odometer gives every requested precision
of Y without any elapsed-time parameter.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
open Ruler

inductive PC where
  | test | reset | addY
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .test => .decX .addY .reset
  | .reset => .incX .test
  | .addY => .incY .test

def state (q : Bool) (y : Nat) : Config PC := ⟨.test,q.toNat,y⟩
def midpoint (q : Bool) (y : Nat) : Config PC := ⟨if q then .addY else .reset,0,y⟩

theorem test (q : Bool) (y : Nat) : Two.step program (state q y)=midpoint q y := by
  cases q <;> rfl

theorem exit (q : Bool) (y : Nat) :
    Two.step program (midpoint q y)=state (!q) (y+q.toNat) := by
  cases q <;> rfl

theorem Code.pc {x : Row} {q a b : Bool} (h : Code x q a b) :
    x 0=true ∧ frame x 1 0=false ∧ frame x 1 1=(!q) ∧ frame x 1 3=(!q) ∧
    low (frame x 1)=(!a) ∧ high (frame x 1)=(!b) := by
  change x 0=true ∧ localRule (x 0) (x 1) (x 2)=false ∧
    localRule (x 1) (x 2) (x 3)=(!q) ∧ localRule (x 3) (x 4) (x 5)=(!q) ∧
    localRule (x (-1)) (x 0) (x 1)=(!a) ∧ localRule (x (-2)) (x (-1)) (x 0)=(!b)
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h (-1) (by decide),h (-2) (by decide)]
  cases q <;> cases a <;> cases b <;> decide

def inspect (x : Row) (w : Nat) :=
  if x 0 then state (select x) (measure (256*(select x).toNat) x w)
  else midpoint (!x 1) (measure (256*(!x 1).toNat+1) x w)

def short (c : Config PC) (w : Nat) : Config PC := {c with y:=c.y%2^w}

theorem observe (q : Bool) (y w : Nat) :
    inspect (start q y) w=short (state q y) w ∧
    inspect (after q y) w=short (midpoint q y) w := by
  have h := code q y
  constructor
  · rw [inspect,if_pos h.pc.1,h.bits.1,decoded]
    rfl
  rw [inspect,(tick q y).1,if_neg (by decide),(tick q y).2.1,Bool.not_not,mid]
  rfl

def whenAt (n : Nat) := 256*(n/2)+n%2
def source (q : Bool) (y : Nat) := iterateSource (Two.step program) (state q y)

theorem jump (q : Bool) (y n : Nat) : source q y (n+2)=source (!q) (y+q.toNat) n := by
  rw [source,source,iterateSource,iterateSource,test,exit]

theorem trace (q : Bool) (y w n : Nat) :
    inspect (frame (start q y) (whenAt n)) w=short (source q y n) w := by
  match n with
  | 0 =>
    rw [show whenAt 0=0 by rfl,Ruler.origin]
    exact (observe q y w).1
  | 1 =>
    rw [source,iterateSource,test]
    exact (observe q y w).2
  | n+2 =>
    rw [show whenAt (n+2)=256+whenAt n by unfold whenAt;omega,Ruler.add,jump]
    change inspect (frame (next (start q y)) (whenAt n)) w=_
    rw [reload]
    exact trace _ _ _ n

theorem cadence (n : Nat) : whenAt (n+1)=whenAt n+(if n%2=0 then 1 else 255) := by
  unfold whenAt
  split <;> omega

theorem growing (q : Bool) (y k : Nat) : source q y (4*k)=state q (y+k) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,show 4*k+4=4*k+2+2 by omega,jump,jump,Bool.not_not,
      show y+q.toNat+(!q).toNat=y+1 by cases q <;> simp,ih,show y+1+k=y+(k+1) by omega]

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
