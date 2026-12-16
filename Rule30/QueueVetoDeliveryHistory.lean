import Rule30.QueueVetoDeliverySource

/-! Install an arbitrary number of actual 11 tests and one 10
test. Every gate is fitted in the same moving row. On the control
branch the operands are 00 at the same command indices. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardRetry (program current input tag)

structure Board (b : Bool) where
  c : Clock
  speed : c.P=rate
  ageZero : c.E=age 0 (input b)
  top : c.d=0
  header : ∀i≥(0:Int),c.x i=socket.base i

def init (b : Bool) : Board b where
  c := {socket.clock with E:=age 0 (input b)}
  speed := rfl
  ageZero := rfl
  top := rfl
  header _ _ := rfl

variable {b : Bool}
namespace Board
variable (s : Board b)

theorem table : Queue.Binary.Loaded s.c program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn,s.top,Int.zero_add,s.header _ (by omega),
    Copper.GuardFork.Socket.base,if_neg (by omega),show (↑i:Int).toNat=i by omega]
  change ((Queue.Fast.raw program)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

def add (i t : Nat) (z : Bool) : Job where
  c := s.c
  dyad k := by rw [s.speed];exact socket.dyad k
  i := i
  t := t
  a := !b
  b := z

def advance (i t : Nat) (z : Bool) : Board b where
  c := (s.add i t z).clock
  speed := s.speed
  ageZero := s.ageZero
  top := s.top
  header r l := by
    have p := (s.add i t z).inside
    change _<s.c.d at p
    exact ((s.add i t z).upper r (by rw [s.top] at p;omega)).trans (s.header r l)

def stretch : Clock where
  x := s.c.x
  d := s.c.d
  P := stride
  E := s.c.E
  B := s.c.distance
  H i l := by
    rw [stride,←s.speed,Nat.mul_comm]
    exact s.c.fixed _ _ l
  L k := by
    rw [stride,←s.speed,Nat.mul_assoc]
    exact (Copper.Fuse.oddChange (s.c.change k) (by decide : 5%2=1)).1

theorem stretched (k : Nat) : s.stretch.tap k=s.c.tap k := by
  apply (s.stretch.change k).unique
  rw [Clock.row,show s.stretch.P=5*rate from rfl,←s.speed,Nat.mul_assoc]
  exact Copper.Fuse.oddChange (s.c.change k) (by decide : 5%2=1)

end Board

def history (b : Bool) : Nat → Board b
  | 0 => init b
  | n+1 => (history b n).advance (early n) (openAt b n) (!b)

def trial (b : Bool) (n : Nat) := (history b n).add (early n) (openAt b n) (!b)
def last (b : Bool) (n : Nat) := (history b (n+1)).add (late n) (sendAt b n) false
def ready (b : Bool) (n : Nat) := (history b (n+1)).advance (late n) (sendAt b n) false
def clock (b : Bool) (n : Nat) := (ready b n).stretch

theorem earlier (b : Bool) (j n : Nat) (l : j<n) :
    Saved (history b n).c (trial b j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
    · exact (trial b j).saved
    apply (ih u).retain (trial b n) rfl
    · change 5≤early j;unfold early;omega
    change early j+96≤early n
    unfold early;omega

theorem preserved (b : Bool) (j n : Nat) (l : j≤n) :
    Saved (ready b n).c (trial b j) := by
  apply (earlier b j (n+1) (by omega)).retain (last b n) rfl
  · change 5≤early j;unfold early;omega
  change early j+96≤late n
  unfold early late;omega

theorem finalGate (b : Bool) (n : Nat) : Saved (ready b n).c (last b n) :=
  (last b n).saved

end Rule30.QueueVeto.Delivery
