import Rule30.BobbinLogicReturnCyclerTwinStreamCall

/-! The next stream can depend on the newly computed total.
The binary setup for a finite list of rounds contains spare bank
copies. The list still bounds the number of calls. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 12000

abbrev Choice := Digit → Word

def issue (f : Choice) : Template → Recipe
  | .text u => .text fun d => delay u 0 (f d)
  | .copy => .copy
  | .append a b => .append (issue f a) (issue f b)

def proceed (f : Choice) (c : Call) : Call :=
  ⟨issue f (program (code c)),fun d => ⟨0,delayed [] 0 (f d)⟩⟩

def selected (f : Choice) (u : Word) := f (phase u.length)

theorem rawIssue (f : Choice) (v : Word) (t : Template) :
    scan 0 (raw v (selected f v) t)=⟨0,emit v (issue f t)⟩ := by
  induction t with
  | text u => exact readBuffer _ _ _
  | copy => exact Energy.install _ _
  | append a b ia ib => exact joinScan ia ib

theorem resume (f : Choice) (c : Call) (v : Word) :
    result (proceed f c) v=scan 0 (input c v (selected f v)) := by
  exact (joinScan (rawIssue f v (program (code c))) (scanPieces [] 0 (selected f v))).symm

theorem twiceRun (f : Choice) (c : Call) (v w : Word) :
    let u := run v w
    let z := selected f u
    let x := input (proceed f c) v w
    read x (stamp x (duration w+duration z))=result c (run u z) := by
  dsimp only
  rw [Fifo.exact,turns.add,computedCall,resume,computedCall]

def prepare (c : Call) : List Choice → Call
  | [] => c
  | f::fs => proceed f (prepare c fs)

def walk (u : Word) : List Choice → Word
  | [] => u
  | f::fs => walk (run u (selected f u)) fs

def elapsed (u : Word) : List Choice → Nat
  | [] => 0
  | f::fs => duration (selected f u)+elapsed (run u (selected f u)) fs

theorem many (c : Call) (fs : List Choice) (v w : Word) :
    turns (scan 0 (input (prepare c fs) v w)) (duration w+elapsed (run v w) fs)=
      result c (walk (run v w) fs) := by
  induction fs generalizing v w with
  | nil => exact computedCall c v w
  | cons f fs ih =>
    rw [prepare,elapsed,turns.add,computedCall,resume,ih,walk]

theorem allFuture (c : Call) (fs : List Choice) (v w : Word) (k : Nat) :
    let x := input (prepare c fs) v w
    read x (stamp x (duration w+elapsed (run v w) fs+k))=
      turns (result c (walk (run v w) fs)) k := by
  dsimp only
  rw [Fifo.exact,turns.add,many]

theorem halts (c : Call) (fs : List Choice) (v w : Word) :
    (∃n,line source (input (prepare c fs) v w) n=[]) ↔ drains (result c (walk (run v w) fs)) := by
  rw [Fifo.halt,Depth.drop _ (duration w+elapsed (run v w) fs),many]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
