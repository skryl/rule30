import Rule30.ForwardLoomTreadlePin

/-! Route each old first-layer answer back as the very next
input of the Treadle register. All nine labels survive this
operation, which no longer consumes any external data. -/
namespace Rule30.ForwardLoom.Skein
open HiddenTile.Holly (Phase data)
open Braid.Scan (rule110)

def move (i : Phase) : Phase := [6,1,4,7,5,3,8,0,2][i.val]!
def digit (i : Phase) := (data i).testBit 7

def walk (i : Phase) : Nat → Phase
  | 0 => i
  | n+1 => move (walk i n)

def value (i : Phase) (n : Nat) := digit (walk i n)

theorem closure (q : Treadle.Four) :
    move (Treadle.station q)=Treadle.station (q.push q.old) := by
  cases q
  decide +revert +kernel

theorem zeroOnly : ∀i : Phase,move i=1 ↔ i=1 := by decide +kernel
theorem turn8 : ∀i : Phase,walk i 8=i := by decide +kernel

theorem combine (i : Phase) (m n : Nat) : walk i (m+n)=walk (walk i m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,walk,ih,walk]

theorem zeroWalk (i : Phase) (n : Nat) : walk i n=1 ↔ i=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,zeroOnly,ih]

theorem lap (i : Phase) (n : Nat) : walk i (8*n)=i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,combine,ih,turn8]

theorem wrapped (i : Phase) (n : Nat) : value i (n+8)=value i n := by
  rw [value,combine,turn8];rfl

theorem basis : ∀i : Phase,value i 4=rule110 (value i 0) (value i 1) (value i 2) :=
  by decide +kernel

theorem recurrence (i : Phase) (n : Nat) :
    value i (n+4)=rule110 (value i n) (value i (n+1)) (value i (n+2)) := by
  unfold value
  rw [combine,combine i n 1,combine i n 2]
  exact basis _

def seed (a b c : Bool) : Phase := [1,2,4,3,8,5,6,0][4*a.toNat+2*b.toNat+c.toNat]!

theorem allTriples (a b c : Bool) :
    let i := seed a b c
    value i 0=a ∧ value i 1=b ∧ value i 2=c := by decide +revert +kernel

theorem distinct (i : Phase) :
    let v := value i
    (∀k : Fin 8,v k.val=false) ↔ i=1 := by decide +revert +kernel

end Rule30.ForwardLoom.Skein
