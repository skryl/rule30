import Rule30.TideCursor

/-! An edit at the first release, followed by an optional correction
on the rightmost ray after 2,048 ticks. A separate support theorem
shows this realizes a single two-part erasure at that later date. -/
namespace Rule30.TideKernel.Echo
open Cursor

def period : Nat := 2048

def restart (p u a : Nat) (wake ray : Bool) :=
  let first := change (ticks p 0 (u%11)) a (!wake)
  let later := change (ticks first (u%11) period) (a+period) (wake != ray)
  ticks later ((u+period)%11) (skip (u+period))

def result (z u a t : Nat) (wake ray : Bool) :=
  score (blocks (restart (blocks z (u/11)) u a wake ray) (rounds t (u+period)))

theorem finish (z u a t p q v : Nat) (wake ray b : Bool)
    (h : blocks z (u/11)=p) (r : restart p u a wake ray=q)
    (j : blocks q (rounds t (u+period))=v) (e : score v=b) :
    result z u a t wake ray=b := by
  rw [result,h,r,j,e]

end Rule30.TideKernel.Echo
