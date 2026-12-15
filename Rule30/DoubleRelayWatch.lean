import Rule30.DoubleRelayGuardTile
import Rule30.DoubleRelayBalanceLoad
import Rule30.TwoFiveReceiver
import Rule30.RayPeriod

/-!
A moving two-cell Y countdown head immediately east of a binary X bank.
The head carries the enable bit. Its distance from a fixed receiving
site gives the remaining instructions without a time coordinate.
-/
namespace Rule30.Two.Feedback.Five.Watch
open Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine

structure Layout where
  rate : Nat
  width : Nat
  capacity : Nat

namespace Layout

def device := Device.key 4

def beat (c : Layout) := c.rate+1
def ticks (c : Layout) (n : Nat) := c.beat*n
def blocks (c : Layout) := (c.capacity+12)/13
def limit (c : Layout) := 13*c.blocks
def cost (c : Layout) := c.beat*c.blocks
def endTime (c : Layout) := 13*(c.cost+c.width)
def rounds (c : Layout) := Receiver.rounds c.endTime
def delay (c : Layout) := Handoff.delay c.rounds device
def size (c : Layout) := Handoff.span c.rounds device+c.delay
def station (c : Layout) : Int := 6*(5+↑device.turns+↑c.delay)+9*↑c.width
def head (c : Layout) (n : Nat) := c.station-↑(c.ticks n)
def output (c : Layout) := Receiver.arm c.endTime device

def packet (c : Layout) (a : Nat) (q : Bool) : Row := fun j =>
  if j<0 then OutPort.tape (OutPort.binary a c.width) c.output j
  else if j=0 then q else decide (j=1)

def raw (c : Layout) (a : Nat) (q : Bool) (n : Nat) :=
  Balance.back (c.packet a q) (c.ticks n)

def board (c : Layout) (a : Nat) (q : Bool) (n : Nat) : Row :=
  fun j => c.raw a q n (j-c.head n)

variable (c : Layout) (a : Nat) (q : Bool) (n : Nat)

theorem positive : 0<c.beat := by unfold beat;omega
theorem mul : c.ticks n=c.beat*n := rfl
theorem sum (m : Nat) : c.ticks (n+m)=c.ticks n+c.ticks m := by
  rw [mul,mul,mul,Nat.mul_add]
theorem zero : c.ticks 0=0 := by rw [mul,Nat.mul_zero]
theorem one : c.ticks 1=c.beat := by rw [mul,Nat.mul_one]
theorem covers : c.capacity≤c.limit := by unfold limit blocks;omega
theorem total : c.ticks c.limit=13*c.cost := by rw [ticks,limit,cost,Nat.mul_left_comm]
theorem stop : c.endTime=c.ticks c.limit+13*c.width := by rw [endTime,total,Nat.mul_add]

theorem armed : OutPort.Armed (c.packet a q) (OutPort.binary a c.width) c.output :=
  ⟨fun _ h => if_pos h,rfl⟩

theorem gate : c.packet a q 0=q := rfl

theorem tail (j : Int) (hj : 2≤j) : c.packet a q j=false := by
  rw [packet,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

theorem blank : Balance.Blank (c.packet a q) := fun _ h => c.tail _ _ _ (by omega)
theorem rawZero : c.raw a q 0=c.packet a q := by rw [raw,zero,Balance.back]
theorem restore : Ruler.frame (c.raw a q n) (c.ticks n)=c.packet a q :=
  (c.blank a q).restore _

private theorem rotate (j : Int) (hj : 0≤j) :
    Ruler.frame (c.packet a q) 1 j=c.packet a (!q) j := by
  by_cases h : 2≤j
  · exact Ruler.same (x:=c.packet a q) (y:=fun _ => false) (c.tail a q) 1 j h |>.trans
      (by rw [c.tail _ _ _ h];rfl)
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · cases q <;> rfl
  rfl

def flip (q : Bool) (k : Nat) := if k%2=0 then q else !q

theorem upper (j : Int) (hj : 0≤j) :
    c.raw a q n j=c.packet a (flip q (c.ticks n)) j := by
  have p (k : Nat) (i : Int) (h : 0≤i) :
      Ruler.frame (c.packet a (flip q k)) k i=c.packet a q i := by
    induction k with
    | zero => rw [Ruler.origin];rfl
    | succ k ih =>
      have eq : (!flip q (k+1))=flip q k := by
        unfold flip
        split <;> split <;> first | omega | simp
      rw [Nat.add_comm,Ruler.add,Nat.add_comm 1 k]
      have r := Ruler.same (c.rotate a (flip q (k+1))) k i h
      rw [eq] at r
      exact r.trans ih
  refine Balance.reflect (t:=c.ticks n) (c.blank a q |>.back _) (c.blank a _) ?_ j hj
  intro i hi
  rw [(c.blank a q).restore]
  exact (p _ i hi).symm

theorem far (j : Int) (hj : c.head n+1<j) : c.board a q n j=false := by
  rw [board,upper _ _ _ _ _ (by omega),tail _ _ _ _ (by omega)]

theorem top : c.board a q n (c.head n+1)=true := by
  rw [board,show c.head n+1-c.head n=1 by omega,upper _ _ _ _ _ (by decide)]
  rfl

theorem bit : c.board a q n (c.head n)=flip q (c.ticks n) := by
  rw [board,Int.sub_self,upper _ _ _ _ _ (by decide),gate]

theorem advance (m : Nat) :
    run (c.board a q (n+m)) (c.ticks n)=c.board a q m := by
  funext j
  unfold board
  rw [Recurrent.translate]
  have r : Ruler.frame (c.raw a q (n+m)) (c.ticks n)=c.raw a q m := by
    rw [raw,raw,sum,(c.blank a q).recover]
  have s := congrFun r (j-c.head m)
  rw [Ruler.frame] at s
  rw [← s]
  congr 1
  unfold head
  rw [sum]
  omega

theorem next : run (c.board a q (n+1)) c.beat=c.board a q n := by
  rw [Nat.add_comm,← c.one,c.advance]

theorem approach (i : Nat) (e : i≤n) :
    run (c.board a q n) (c.ticks i)=c.board a q (n-i) := by
  simpa [Nat.add_sub_of_le e] using c.advance a q i (n-i)

end Layout
end Rule30.Two.Feedback.Five.Watch
