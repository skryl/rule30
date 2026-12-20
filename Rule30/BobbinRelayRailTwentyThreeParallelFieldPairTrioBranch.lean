import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioBank

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An instruction consumes one live counter, offers a zero pin,
and produces another live counter on the same run. The branch
can write either of two arbitrary constants, chosen by the
input counter itself. A pass can perform signed translation.
Every instruction of the same capacity has identical timing.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Branch
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

structure Op (N : Nat) where
  test : Bool
  skip : Nat
  onZero : Nat
  onHigh : Nat
  size : skip+onZero+onHigh=N
  deriving Repr

variable {N : Nat}

def Op.allowed (a : Op N) (i : Nat) := a.test=true ∨ 0<i+a.onHigh
def Op.next (a : Op N) (i : Nat) :=
  if a.test then (if i=0 then a.onZero else a.onHigh) else i+a.onHigh-1
def Op.bit (a : Op N) (i : Nat) := a.test ^^ decide (i=0)

def Op.west (a : Op N) (s : Tape) :=
  Words.spend a.skip a.onZero a.onHigh false (Reset.setup s)
def Op.stock (a : Op N) (s : Tape) := Recover.inspect a.test (a.west s)
def ticks (N : Nat) := 672+(Words.duration N+48)+240
def cells (N : Nat) := 1058+Words.rays N+354

theorem geometry (N : Nat) :
    ticks N=2016+1392*N ∧ cells N=2972+2080*N := by
  unfold ticks cells Words.duration Words.periods Words.rays
  omega

theorem Op.budget (a : Op N) (l : a.allowed i) :
    0<Recover.left a.test i+Words.select a.onZero a.onHigh (Recover.signal a.test i) ∧
    Recover.left a.test i+Words.select a.onZero a.onHigh (Recover.signal a.test i)-1=a.next i := by
  cases e : a.test <;> cases i <;>
    simp [allowed,Recover.left,Words.select,Recover.signal,next,e] at l ⊢ <;> omega

theorem Op.issue (a : Op N) (hn : 2≤n) (h : Words.Stored x n i)
    (d : drop x n=a.stock s) (l : a.allowed i) :
    let y := steps x (672+(Words.duration N+48))
    let m := n+1058+Words.rays N
    steps x 216 (n+278)=a.bit i ∧
    Running y m (4*a.next i) (Recover.signal a.test i) ∧
    drop y m=Reset.setup s := by
  rw [stock] at d
  obtain ⟨p,u,e⟩ := Recover.acquire hn h d
  rw [west] at e
  obtain ⟨z,j⟩ := a.budget l
  have y := Words.legal (by omega) u e z
  rw [a.size,j,Bool.xor_false,←steps_add] at y
  exact ⟨p,y⟩

theorem Op.step (a : Op N) (hn : 2≤n) (h : Words.Stored x n i)
    (d : drop x n=a.stock s) (l : a.allowed i) :
    steps x 216 (n+278)=a.bit i ∧
    Words.Stored (steps x (ticks N)) (n+cells N) (a.next i) ∧
    drop (steps x (ticks N)) (n+cells N)=s := by
  obtain ⟨g,q,u⟩ := a.issue hn h d l
  have y := Reset.convert (by omega) q u
  rw [ticks,cells,steps_add,←Nat.add_assoc n,←Nat.add_assoc n]
  exact ⟨g,y⟩

def branch (u v : Nat) (l : u+v≤N) : Op N := ⟨true,N-(u+v),u,v,by omega⟩
def shift (v : Nat) (l : v≤N) : Op N := ⟨false,N-v,0,v,by omega⟩

theorem test (u v : Nat) (l : u+v≤N) :
    (branch u v l).allowed i ∧ (branch u v l).next i=(if i=0 then u else v) ∧
    (branch u v l).bit i=decide (0<i) := by
  cases i <;> simp [branch,Op.allowed,Op.next,Op.bit]

theorem move (v : Nat) (l : v≤N) :
    ((shift v l).allowed i ↔ 0<i+v) ∧ (shift v l).next i=i+v-1 ∧
    (shift v l).bit i=decide (i=0) := by
  simp [shift,Op.allowed,Op.next,Op.bit]

end Branch

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
