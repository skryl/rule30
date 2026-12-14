import Rule30.CompassPilotPath

/-!
The mask stream and one moving bit enter a two-state accumulator.
Its reset and release times are also part of the fixed calibration.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Queue (Panel)
open Pulse (Word)

def collect (z : Bool) (p : Bool × Bool) := z ^^ (p.1 && p.2)

def feed : Word → Trace → Nat → List (Bool × Bool)
  | [], _, _ => []
  | b::u, x, t => (b,x t)::feed u x (t+1)

theorem parity (m : Word) (x : Trace) (t : Nat) (z : Bool) :
    (feed m x t).foldl collect z=(z ^^ weighted m x t) := by
  induction m generalizing t z with
  | nil => simp [feed,weighted]
  | cons b u ih =>
    rw [feed,List.foldl_cons,ih,collect]
    simp only [weighted,Bool.xor_assoc]

def release (q : Panel) (x : Row) (k : Nat) :=
  (feed (block q k) (channel q x k) 0).foldl collect false

theorem observed {q : Panel} {x : Row} {N : Nat} (h : Board q x N) (k : Nat) :
    release q x k=N.testBit k := by
  rw [release,parity,Bool.false_xor]
  exact digit h k

theorem sent (m : Word) (x : Trace) (t : Nat) :
    (feed m x t).length=m.length := by
  induction m generalizing t with
  | nil => rfl
  | cons b u ih => rw [feed,List.length_cons,List.length_cons,ih]

theorem pulses (q : Panel) (x : Row) (k : Nat) :
    (feed (block q k) (channel q x k) 0).length=2^k+1 := by
  rw [sent,block,countMask]

end Rule30.Rotor.Front.Pair.Compass.Pilot
