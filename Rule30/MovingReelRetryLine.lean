import Rule30.MovingReelRetryLetter

/-! A contact born far to the east crosses an arbitrary homogeneous
strip before reaching the fixed retry station. -/
namespace Rule30.MovingReel
namespace Retry
open CyclicScan
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

def line : Nat → Row
  | 0 => Retry.load feeder
  | m+1 => (railPort true).load (line m)

def dest (m : Nat) : Int := 8+6*↑m

def Courier (x : Row) (m : Nat) (v : Bool) :=
  LeftEq (view x (dest m)) (line m) ∧ (showBit v).placed (view x (dest m))

def Source (x : Row) (m : Nat) (s : Register) :=
  Producing (view x (dest m+13)) (line m) .start s

variable {x : Row} {m : Nat} {v : Bool} {s : Register}

theorem Source.result (h : Source x m s) : run x 14 (dest m+5)=s.answer := by
  have a := Producing.hit h
  rw [view_run,view,show dest m+13+ -8=dest m+5 by omega] at a
  exact a

theorem Source.contact (h : Source x m s) : Courier (run x 24) m s.answer := by
  have a := Producing.take h
  rw [show view x (dest m+13)=Twin.after x 0 (dest m+13) by rfl,
    Twin.combine,show dest m+13+ -13=dest m by omega,(Mint.initial s).1] at a
  exact a

theorem Courier.next (h : Courier x (m+1) v) : Courier (run x 10) m (!v) := by
  have a := railPort.go (b:=true) (y:=line m) h.2 (datum.ok _) h.1
  rw [show view x (dest (m+1))=Twin.after x 0 (dest (m+1)) by rfl,Twin.combine,
    show dest (m+1)+ -6=dest m by unfold dest;omega,readPort.bit] at a
  simpa [Courier,Twin.after] using a

theorem Courier.arrive (h : Courier x m v) :
    Sender (run x (10*m)) (initial (v ^^ decide (m%2=1))) := by
  induction m generalizing x v with
  | zero =>
    rw [Sender,Dispatch,first]
    simpa [Courier,dest,line,run] using h
  | succ m ih =>
    rw [show 10*(m+1)=10+10*m by omega,run_add]
    have k := ih h.next
    by_cases e : m%2=1
    · simpa [e,show (m+1)%2=0 by omega] using k
    simpa [e,show (m+1)%2=1 by omega] using k

theorem line.pins (m : Nat) : Pins (line m) (16*m) railTail := by
  induction m with
  | zero => intro i l u;omega
  | succ m ih =>
    rw [line,Nat.mul_succ,Nat.add_comm]
    have z := preserve (railPort.safe true) ih
    intro i l u
    exact (z i l u).trans (railTail.load i u).symm

theorem Courier.segment (h : Courier x m v) (i : Int)
    (a : dest m-16*↑m≤i) (b : i≤dest m-32) :
    x i=field (12+dest m) i := by
  let j := i-dest m
  have k := (h.1 j (by unfold j;omega)).trans (line.pins m j (by unfold j;omega)
    (by unfold j;omega))
  rw [view,show dest m+j=i by unfold j;omega,railTail,if_pos (by unfold j;omega),
    field,show 12-j=12+dest m-i by unfold j;omega] at k
  exact k

theorem Courier.tone (h : Courier x m v) (t : Nat) (l : t+1000≤10*m) :
    run x t (-948)=field (12+dest m+5*↑t) (-948) := by
  induction m generalizing t x v with
  | zero => omega
  | succ m ih =>
    by_cases u : t<10
    · rw [←field.orbit]
      apply light_cone
      intro i r s
      exact h.segment i (by unfold dest;omega) (by unfold dest;omega)
    rw [show t=10+(t-10) by omega,run_add,ih h.next _ (by omega),field,field,
      show (12+dest m+5*↑(t-10:Nat)- -948)%14=
        (12+dest (m+1)+5*↑(10+(t-10):Nat)- -948)%14 by unfold dest;omega]

end Retry
end Rule30.MovingReel
