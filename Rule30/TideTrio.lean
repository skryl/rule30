import Rule30.TideCursor

/-! Packed calculation of three switchable carrier intervals.
The second and third switches occur after 548 and 3257 ticks. -/
namespace Rule30.TideKernel.Trio
open Cursor

def short : Nat := 548
def long : Nat := 2709

def restart (p u a : Nat) (f g b : Bool) :=
  let first := change (ticks p 0 (u%11)) a (!f)
  let mid := change (ticks first (u%11) short) (a+short) (f != g)
  let last := change (ticks mid ((u+short)%11) long) (a+short+long) (g != b)
  ticks last ((u+short+long)%11) (skip (u+short+long))

def result (z u a t : Nat) (f g b : Bool) :=
  score (blocks (restart (blocks z (u/11)) u a f g b) (rounds t (u+short+long)))

theorem finish (z u a t p q v : Nat) (f g b r : Bool)
    (h : blocks z (u/11)=p) (s : restart p u a f g b=q)
    (j : blocks q (rounds t (u+short+long))=v) (e : score v=r) :
    result z u a t f g b=r := by
  rw [result,h,s,j,e]

end Rule30.TideKernel.Trio
