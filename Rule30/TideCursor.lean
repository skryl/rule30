import Rule30.TideKernel

/-! Partition a driven computation at any chosen eastern edit date.
The receiver samples at phase two of its eleven-tick clock. -/
namespace Rule30.TideKernel.Cursor

def drive (n : Nat) : Nat := if n%11=0 ∨ n%11=9 then 0 else 1

def ticks (v d : Nat) : Nat → Nat
  | 0 => v
  | n+1 => cycleBit (ticks v d n) (drive (d+n))

def skip (u : Nat) := 11-u%11
def rounds (t u : Nat) := t/11-(u/11+1)

def change (v a : Nat) (f : Bool) := if f then v ^^^ (1 <<< (a-6)) else v

def restart (p u a : Nat) (f : Bool) :=
  ticks (change (ticks p 0 (u%11)) a f) (u%11) (skip u)

def result (z u a t : Nat) (f : Bool) :=
  score (blocks (restart (blocks z (u/11)) u a f) (rounds t u))

theorem finish (z u a t p q v : Nat) (flip b : Bool)
    (h : blocks z (u/11)=p) (r : restart p u a flip=q)
    (j : blocks q (rounds t u)=v) (e : score v=b) :
    result z u a t flip=b := by
  rw [result,h,r,j,e]

end Rule30.TideKernel.Cursor
