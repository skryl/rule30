import Rule30.CompassPilotAlarm

/-!
A finite controller on a fixed script. Accumulation uses two data
bits in addition to the current key and pending letter. The
measurement mask and separators belong to the external script.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Queue (Panel)
open Pulse (Word)

inductive Input where
  | read (mask cell : Bool)
  | save
  | enter

structure Machine where
  scan : Scanner
  saved : Bool
  parity : Bool

abbrev Rule := Scanner → Pair → Scanner

def idle (s : Scanner) : Machine := ⟨s,false,false⟩

def work (f : Rule) (x : Machine) : Input → Machine
  | .read m b => { x with parity := collect x.parity (m,b) }
  | .save => ⟨x.scan,x.parity,false⟩
  | .enter => idle (f x.scan (x.saved,x.parity))

def readsOf (l : List Pair) : List Input :=
  l.map fun p => .read p.1 p.2

def packets (q : Panel) (x : Row) (k : Nat) :=
  readsOf (feed (block q k) (channel q x k) 0)

def script (q : Panel) (x : Row) (k : Nat) :=
  (packets q x (k+1)++[.save])++(packets q x (k+2)++[.enter])

theorem load (f : Rule) (s : Machine) (u : List Pair) :
    (readsOf u).foldl (work f) s={ s with parity := u.foldl collect s.parity } := by
  induction u generalizing s with
  | nil => rfl
  | cons p u ih =>
    change (readsOf u).foldl (work f) (work f s (.read p.1 p.2))=_
    rw [ih]
    rfl

theorem readOne (f : Rule) (q : Panel) (x : Row) (k : Nat) (s : Scanner) (y : Bool) :
    (packets q x k).foldl (work f) ⟨s,y,false⟩=⟨s,y,release q x k⟩ := by
  rw [packets,load];rfl

theorem pairStep (f : Rule) (q : Panel) (x : Row) (k : Nat) (s : Scanner) :
    (script q x k).foldl (work f) (idle s)=idle (f s (inputs q x k)) := by
  simp only [script,List.foldl_append,idle,readOne,List.foldl_cons,List.foldl_nil,work,inputs]

def controlQ (q : Panel) (x : Row) : Nat → Machine
  | 0 => (script q x 0).foldl (work feedQ) (idle (0,none))
  | n+1 => (script q x (3*(n+1))).foldl (work feedQ) (controlQ q x n)

def controlR (x : Row) : Nat → Machine
  | 0 => idle (0,Ring.Sensor.head (Ring.Sensor.column x))
  | n+1 => (script HeadPilot.q x (4*n)).foldl (work feedR) (controlR x n)

theorem streamQ (q : Panel) (x : Row) (n : Nat) :
    controlQ q x n=idle (scanQ q x n) := by
  induction n with
  | zero => rw [controlQ,pairStep];rfl
  | succ n ih => rw [controlQ,ih,pairStep];rfl

theorem streamR (x : Row) (n : Nat) :
    controlR x n=idle (scanR x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [controlR,ih,pairStep];rfl

theorem onQueue (w : Word) (n : Nat) :
    let p := Plan.pilot.prog
    light (controlQ (Queue.panel p) ((Queue.code p).row w) n).scan=true ↔
      w.length≤n ∧ marked w := by
  dsimp only
  rw [streamQ]
  exact queueAlarm _ _

theorem onRing (w : Word) (n : Nat) :
    light (controlR (Ring.code.row w) n).scan=true ↔ w.length≤n ∧ marked w := by
  rw [streamR]
  exact ringAlarm _ _

end Rule30.Rotor.Front.Pair.Compass.Pilot
