import Rule30.ForwardLoomCycleFamily

/-! A periodic western supply for an actual infinite continuation
of the 18-tick register. The first column has the even commands of
Cycle.hold interspersed with the compulsory high beats. -/
namespace Rule30.ForwardLoom.Cycle.Live
open Seam
open Watched.Control (Rail Pair push shove build)

def rotate (w : Nat) := ((w >>> 1) &&& 131071) ||| ((w &&& 1) <<< 17)
def back (p : Nat × Nat) := (rotate p.1 ^^^ (p.1 ||| p.2),p.1)
def column : Nat → Nat × Nat
  | 0 => (179195,0)
  | i+1 => back (column i)

def field (t i : Nat) : Pair :=
  ((column i).1.testBit (t%18),(column i).2.testBit (t%18))
def ground (t : Nat) : Rail := fun i => (field t i).1
def command (t : Nat) := (179195 : Nat).testBit (t%18)
def supply := ground 0

theorem period (t : Nat) : ground (t+18)=ground t := by
  funext i
  rw [ground,ground,field,field,show (t+18)%18=t%18 by omega]

private theorem bit (w t : Nat) :
    (rotate w).testBit (t%18)=w.testBit ((t+1)%18) := by
  rw [rotate,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 131071=2^17-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%18<17
  · simp [h,show ¬17≤t%18 by omega,show 1+t%18=(t+1)%18 by omega]
  simp [show t%18=17 by omega,show (t+1)%18=0 by omega]

theorem backward (t i : Nat) :
    field t (i+1)=push (ground (t+1) i) (field t i) := by
  simp only [field,column,back,Nat.testBit_xor,Nat.testBit_or,bit,
    ground,push,localRule]

theorem retreat (t : Nat) : shove (ground (t+1)) (command t)=ground t := by
  have m (i : Nat) : Watched.Control.pairs (ground (t+1)) (command t,false) i=field t i := by
    induction i with
    | zero => simp [field,column,command,Watched.Control.pairs]
    | succ i ih => rw [Watched.Control.pairs,backward t i,ih]
  funext i
  exact congrArg Prod.fst (m i)

def orders : Nat → Nat → Word
  | _,0 => []
  | t,n+1 => command t::orders (t+1) n

theorem schedule (t n : Nat) :
    Recall.pre (orders t n) (ground (t+n))=ground t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [orders,Recall.pre,show t+(n+1)=t+1+n by omega,ih,retreat]

theorem restart : Recall.pre Cycle.hold supply=supply := by
  have g := schedule 0 18
  rw [period] at g
  rw [show Cycle.hold=orders 0 18 by decide +kernel]
  exact g

end Rule30.ForwardLoom.Cycle.Live
