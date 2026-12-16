import Rule30.WatchHeadCanalTwinNorTimingRestart

/-! Three initial data blocks emit a, one and b. Their successors
carry a and b together. A final 100 appends zero, then the n drain
blocks consume every preceding generated zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
open Rule30.CyclicScan.Twin (Bits)
open Write (letter eval)
open FIFO (zeros pads flush Fits)
open Meter.Thirteen
open Compass.Pulse (Word)
set_option Elab.async false

def invert (z : Bits) : Bits := (!z.1,!z.2)
def emit : Write.Program :=
  [Write.command Write.send,(Write.one,id),Write.command Write.send]
def sender (n : Nat) := zeros (3*n)++emit
def drain (n : Nat) := (Write.zero,invert)::flush n
def code (n : Nat) := sender n++drain n
def count (n : Nat) := 4*n+4
def boundary (n : Nat) := 3*n+3

def ending (a b : Bool) := letter a++(letter true++(letter b++letter false))
def tape (n : Nat) (a b : Bool) := pads (3*n)++ending a b
def pending (n : Nat) (a b : Bool) := letter false++(FIFO.blank (3*n)++[a,true,b])

theorem sizes (n : Nat) :
    (sender n).length=boundary n ∧ (drain n).length=n+1 ∧ (code n).length=count n := by
  simp [sender,drain,code,zeros,flush,emit,boundary,count]
  omega

theorem sent (n : Nat) (a b : Bool) : eval (sender n) (FIFO.initial a b)=(b,a) := by
  rw [sender,eval,List.foldl_append]
  change eval emit (eval (zeros (3*n)) (FIFO.initial a b))=_
  rw [FIFO.zeroEval]
  cases a <;> cases b <;> rfl

theorem drained (n : Nat) (a b : Bool) : eval (drain n) (b,a)=Dial.bits (a,b) :=
  FIFO.flushEval n (!b,!a)

theorem total (n : Nat) (a b : Bool) : eval (code n) (FIFO.initial a b)=Dial.bits (a,b) := by
  rw [code,eval,List.foldl_append]
  change eval (drain n) (eval (sender n) (FIFO.initial a b))=_
  rw [sent,drained]

theorem triple (a b : Bool) (u : Word) :
    Fits emit (FIFO.initial a b) (ending a b++u) (letter false++(u++[a,true,b])) := by
  rw [emit,ending]
  simp only [List.append_assoc]
  rw [Fits]
  refine ⟨letter true++(letter b++(letter false++u)),?_,?_⟩
  · cases a <;> rfl
  rw [Fits]
  refine ⟨letter b++(letter false++(u++[a])),?_,?_⟩
  · simp only [List.append_assoc]
    cases a <;> rfl
  rw [Fits]
  refine ⟨letter false++(u++[a,true]),?_,?_⟩
  · simp only [List.append_assoc]
    cases a <;> cases b <;> rfl
  rw [Fits,List.append_assoc,List.append_assoc]
  cases a <;> cases b <;> rfl

theorem staged (n : Nat) (a b : Bool) :
    Fits (sender n) (FIFO.initial a b) (tape n a b) (pending n a b) := by
  apply (FIFO.fill (3*n) (ending a b) (FIFO.initial a b)).thenDo
  rw [FIFO.zeroEval]
  exact triple a b _

theorem flushed (n : Nat) (a b : Bool) :
    Fits (drain n) (b,a) (pending n a b) (Split.input (a,b)) := by
  rw [drain,Fits]
  refine ⟨FIFO.blank (3*n)++[a,true,b],rfl,?_⟩
  rw [List.append_assoc]
  exact FIFO.drainZeros n [a,true,b,false] (!b,!a)

theorem fits (n : Nat) (a b : Bool) :
    Fits (code n) (FIFO.initial a b) (tape n a b) (Split.input (a,b)) := by
  apply (staged n a b).thenDo
  rw [sent]
  exact flushed n a b

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Timing
