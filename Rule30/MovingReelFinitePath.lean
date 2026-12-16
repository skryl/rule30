import Rule30.MovingReelFinitePins

/-! Travel under a finite bank of returns. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

def route (k : Nat) : Nat → Row
  | 0 => Retry.load (controller k)
  | m+1 => (railPort true).load (route k m)

theorem route.pins (k m : Nat) :
    Pins (route k m) (16*m+(25+(speed*k+2990))) (line m) := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.zero_add,line,route];exact Retry.loadSame (controller.pins k)
  | succ m ih =>
    rw [show 16*(m+1)+(25+(speed*k+2990))=16+(16*m+(25+(speed*k+2990))) by omega]
    exact preserve (railPort.safe true) ih

def Carry (x : Row) (k m : Nat) (v : Bool) :=
  LeftEq (view x (dest m)) (route k m) ∧ (showBit v).placed (view x (dest m))

variable {x : Row} {k m : Nat} {v : Bool}

theorem Carry.next (h : Carry x k (m+1) v) : Carry (run x 10) k m (!v) := by
  have a := railPort.go (b:=true) (y:=route k m) h.2 (datum.ok _) h.1
  rw [show view x (dest (m+1))=Twin.after x 0 (dest (m+1)) by rfl,Twin.combine,
    show dest (m+1)+ -6=dest m by unfold dest;omega,readPort.bit] at a
  simpa [Carry,Twin.after] using a

theorem Carry.arrive (h : Carry x k m v) :
    Delivered (run x (10*m)) k (initial (v ^^ decide (m%2=1))) := by
  induction m generalizing x v with
  | zero =>
    rw [Delivered,Dispatch,first]
    simpa [Carry,dest,route,run] using h
  | succ m ih =>
    rw [show 10*(m+1)=10+10*m by omega,run_add]
    have k := ih h.next
    by_cases e : m%2=1
    · simpa [e,show (m+1)%2=0 by omega] using k
    simpa [e,show (m+1)%2=1 by omega] using k


end Finite
end Retry
end Rule30.MovingReel
