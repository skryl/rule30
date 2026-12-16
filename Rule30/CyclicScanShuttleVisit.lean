import Rule30.CyclicScanShuttlePlan

/-! Direct physical readings of each three-bit head and generated tail
word on fixed sites, with the register returning to sites 10 and 6.
Only two stationary bits are needed because the unbounded mask is read-only. -/
namespace Rule30.CyclicScan.Shuttle.Queue
open ForwardLoom.Braid
open Twin (Bits Update)
open Routing.Op (LeftEq)
open CTS
set_option Elab.async false

def tick (k : Nat) := Dual.period*k
def visit (x : Row) (k : Nat) := run x (tick k)
def read (x : Row) := [x (-63),x (-66),x (-65)]
def emit (x : Row) := [x (-73),x (-72),x (-71)]
def seen (x : Row) (k : Nat) := read (run x (tick k+148))
def sent (x : Row) (k : Nat) := emit (run x (tick k+164))
def seed (v : List Bool) := Shuttle.seed (feed v)

variable {x y : Row} {v : List Bool} {r i : Nat} {z : Bits} {f : Update}

theorem firstRead (h : Twin.Station x (Dual.plate f y) z) :
    read (run x 148)=block (!(f z).1) := by
  have a := Twin.gather (y:=Two.Feedback.Control.Dense.load
    (Dual.device f).tape (socket (Dual.wire y))) h.1 h.2
  have g := Dual.finish (f:=f) (z:=z) a
  rw [Twin.combine] at g
  have q (j : Nat) (l : j<8) :
      (Two.Feedback.Five.packet (Dual.tag (f z))).testBit j=run x 148 (-67+↑j) := by
    have u := g.data j l
    rw [Twin.after,view,Int.zero_add] at u
    exact u
  rw [read,show (-63:Int)= -67+↑(4:Nat) by omega,show (-66:Int)= -67+↑(1:Nat) by omega,
    show (-65:Int)= -67+↑(2:Nat) by omega,←q _ (by decide),←q _ (by decide),←q _ (by decide)]
  exact (show ∀a b : Bool,
    [(Two.Feedback.Five.packet (Dual.tag (a,b))).testBit 4,
     (Two.Feedback.Five.packet (Dual.tag (a,b))).testBit 1,
     (Two.Feedback.Five.packet (Dual.tag (a,b))).testBit 2]=block (!a) by decide)
      (f z).1 (f z).2

theorem lastWrite (h : Twin.Station x (Dual.plate f y) z) :
    emit (run x 164)=block (f z).1 := by
  obtain ⟨a,b,c⟩ := (Dual.outlet h).bits
  change run x 164 (-73)=(f z).1 at a
  change run x 164 (-72)=true at b
  change run x 164 (-71)=(!(f z).1) at c
  rw [emit,a,b,c,block]

theorem visitAdd (x : Row) (j k : Nat) : visit x (j+k)=visit (visit x j) k := by
  rw [visit,tick,Nat.mul_add,run_add]
  rfl

def Ready (x : Row) (v : List Bool) (r : Nat) (z : Bits) :=
  Live x (feed v) (span v*r) z

def Round (x : Row) (v : List Bool) (r : Nat) (z : Bits) (i : Nat) :=
  Live (visit x i) (feed v) (span v*r+i) (memory v z i)

theorem Round.now (h : Round x v r z i) (l : i<span v) :
    Twin.Station (visit x i) (Dual.plate (use v i) (stock (feed v) (span v*r+i+1)))
      (memory v z i) := by
  have g := Live.prepared h
  rw [issued v r l] at g
  exact g

theorem Round.next (h : Round x v r z i) (l : i<span v) : Round x v r z (i+1) := by
  have g := Dual.returns (h.now l)
  rw [action] at g
  rw [Round,visitAdd,←Nat.add_assoc]
  exact g

theorem Round.pins (h : Round x v r z i) (l : i<span v) :
    seen x i=block (symbol v z i) ∧ sent x i=block (!(symbol v z i)) := by
  have a := firstRead (h.now l)
  have b := lastWrite (h.now l)
  rw [action,written,Bool.not_not] at a
  rw [action,written] at b
  rw [seen,sent,run_add,run_add x (tick i) 164]
  exact ⟨a,b⟩

theorem Ready.reaches (h : Ready x v r z) (l : i≤span v) : Round x v r z i := by
  induction i with
  | zero => exact h
  | succ i ih => exact (ih (by omega)).next (by omega)

theorem Ready.lap (h : Ready x v r z) :
    Ready (visit x (span v)) v (r+1) (roll z) := by
  have g := h.reaches (Nat.le_refl _)
  rw [Round,returned] at g
  rw [Ready,Nat.mul_succ]
  exact g

theorem active (v : List Bool) (z : Bits) (e : Row) (r : Nat) :
    Ready (visit (seed v z e) (span v*r)) v r (turns z r) := by
  induction r with
  | zero => rw [Nat.mul_zero];exact Shuttle.launch _ _ _
  | succ r ih =>
    rw [Nat.mul_succ,visitAdd,turns]
    exact ih.lap

end Rule30.CyclicScan.Shuttle.Queue
