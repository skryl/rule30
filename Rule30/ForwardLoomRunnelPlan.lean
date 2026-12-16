import Rule30.ForwardLoomRunnelChunks

/-! A fixed store follows each left group. A fixed judge follows
each right group. The western commands assigned to a group read
its own raw digits, including every internal substitution layer. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly (Phase)
open HiddenTile.Ivy.Fifo (Word)
open Bobbin.Fifo.Depth (tree)
open Plait (label intact start result period6)

def saved (b : Bool) : Phase := if b then 4 else 3

def block (d : Nat) (a b : Word) (k : Nat) :=
  stationAt d a k ++ [.store] ++ stationAt d b k ++ [.judge]
def scan (d : Nat) (a b : Word) : Nat → Script
  | 0 => []
  | k+1 => scan d a b k ++ block d a b k

def program (d : Nat) (a b : Word) (n : Nat) := scan d a b n ++ [.release]
def track (d i j n : Nat) := program d (tree (i+d)) (tree (j+d)) n
def Loaded (x : Row) (d i j n : Nat) := Ready x (track d i j n) 3
def board (d i j : Nat) :=
  row (program d (tree (i+d)) (tree (j+d)) (count d (tree (i+d)))) 3
def span (d : Nat) := 2*width d+2
def duration (d n : Nat) := period6*(span d*n+1)

theorem installed (d i j : Nat) : Loaded (board d i j) d i j (tree i).length := by
  rw [board,sizeAt]
  exact loaded _ _

theorem sizeBlock (d i j k : Nat) :
    (block d (tree (i+d)) (tree (j+d)) k).length=span d := by
  simp only [block,List.length_append,List.length_cons,List.length_nil,widthAt,span]
  omega

theorem sizeScan (d i j n : Nat) :
    (scan d (tree (i+d)) (tree (j+d)) n).length=span d*n := by
  induction n with
  | zero => rw [Nat.mul_zero];rfl
  | succ n ih => rw [scan,List.length_append,ih,sizeBlock,Nat.mul_succ]

theorem runTime (d i j n : Nat) : time (track d i j n)=duration d n := by
  rw [time,track,program,List.length_append,sizeScan]
  rfl

theorem command (a b e : Bool) :
    move .judge (move (digit b) (move .store (move (digit a) (start e))))=
      start (e && (a==b)) := by decide +revert +kernel

theorem store (a : Bool) : move .store (move (digit a) 3)=saved a := by
  cases a <;> rfl

theorem act (d i j k : Nat) (e : Bool) :
    execute (block d (tree (i+d)) (tree (j+d)) k) (start e)=
      start (e && (Plait.label (i+1) k == Plait.label (j+1) k)) := by
  rw [block,append,append,append,effective,effective]
  exact command _ _ e

theorem current (d i j k : Nat) :
    execute (scan d (tree (i+d)) (tree (j+d)) k) 3=start (intact (i+1) (j+1) k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scan,append,ih,act,intact]

theorem verdict (d i j n : Nat) :
    execute (track d i j n) 3=result (intact (i+1) (j+1) n) := by
  rw [track,program,append,current]
  cases intact (i+1) (j+1) n <;> rfl

theorem frozen (d i j k : Nat) :
    execute (scan d (tree (i+d)) (tree (j+d)) k) 6=6 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan,append,ih]
    exact act d i j k false

theorem rejected (d i j n : Nat) : execute (track d i j n) 6=0 := by
  rw [track,program,append,frozen];rfl

theorem lawOfDepth {i j n : Nat} (l : min (tree i).length (tree j).length≤n) :
    intact (i+1) (j+1) n=true ↔ i=j := by
  have a : min (Plait.span (i+1)) (Plait.span (j+1))≤n := by
    rw [Plait.size,Plait.size,Plait.labels,Plait.labels]
    exact l
  rw [Plait.compare a,Nat.succ.injEq]

end Rule30.ForwardLoom.Runnel
