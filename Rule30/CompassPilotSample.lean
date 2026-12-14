import Rule30.CompassPilotSolve

/-!
One parity measurement per bit of the original launch index.
The calibration and all sample dates depend only on the board
and bit address. No lower bit is supplied to a later measurement.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Queue (Panel)
open HeadPilot (live)
open Ruler (frame)

def signalAt (q : Panel) (k : Nat) : Trace := fun t => q.stream t (q.tap k)

theorem anti (q : Panel) (k : Nat) : Anti (signalAt q k) k := by
  intro s
  unfold signalAt
  rw [←Nat.mul_one (2^k),q.stride,decide_eq_true (by decide),Bool.xor_true]

def Board (q : Panel) (x : Row) (N : Nat) :=
  ∀ k a, q.after x a (q.tap k)=signalAt q k (N+a)

theorem boardQ (q : Panel) (N : Nat) : Board q (q.stream N) N := by
  intro k a
  rw [q.clock]
  rfl

theorem boardR (N : Nat) : Board HeadPilot.q (live N) N := by
  intro k a
  rw [Ring.advance,Ring.lower _ _ (Ring.left k)]
  rfl

def block (q : Panel) (k : Nat) := mask (signalAt q k) k
def date (q : Panel) (k i : Nat) := q.P*(6*2^k+i)
def place (q : Panel) (k i : Nat) := q.tap k+↑(date q k i)

def channel (q : Panel) (x : Row) (k : Nat) : Trace :=
  fun i => run x (date q k i) (place q k i)

def sample (q : Panel) (x : Row) (k : Nat) :=
  weighted (block q k) (channel q x k) 0

theorem channelAt {q : Panel} {x : Row} {N : Nat} (h : Board q x N) (k i : Nat) :
    channel q x k i=signalAt q k (i+(N+6*2^k)) := by
  rw [show i+(N+6*2^k)=N+(6*2^k+i) by omega,←h]
  rfl

theorem six (k n : Nat) : (n+6*2^k).testBit k=n.testBit k := by
  have z (u : Nat) : (u+2^k).testBit k=(!u.testBit k) := bitAnti k u
  rw [show n+6*2^k=n+2^k+2^k+2^k+2^k+2^k+2^k by omega,z,z,z,z,z,z]
  simp

theorem digit {q : Panel} {x : Row} {N : Nat} (h : Board q x N) (k : Nat) :
    sample q x k=N.testBit k := by
  have e : channel q x k=fun i => signalAt q k (i+(N+6*2^k)) := funext (channelAt h k)
  rw [sample,e,shift,Nat.zero_add,block,bit (anti q k),six]

theorem bounded {q : Panel} {x y : Row} {k : Nat}
    (h : ∀ i≤2^k, run x (date q k i) (place q k i)=run y (date q k i) (place q k i)) :
    sample q x k=sample q y k := by
  apply localRead
  intro i hi
  rw [block,countMask] at hi
  rw [Nat.zero_add]
  exact h _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Pilot
