import Rule30.BobbinLogicTailBoundaryPulseRun
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairOffsetPositiveSignal

/-! Return to the input encoding after the saved pulse has arrived at
a second receiver. Its raw signal records the conjunction independently
of the subsequent phase-only cleanup. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Field.Pair.BoundaryPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Offset (Phase)

variable {x s : Tape} {n : Nat} {i : Fin 4} {b : Bool}

def restore (p : Phase) : Table :=
  fun q => entering (Offset.next p false (Offset.Positive.inverse q))

def tail (p : Phase) (s : Tape) :=
  Offset.Positive.load (Pair.instruction (restore p) s)

def slot (p : Phase) (b : Bool) (s : Tape) := load b (tail p s)

theorem recover (p : Phase) (b : Bool) (i : Fin 4) :
    restore p (Offset.Positive.target (request b i) (update b i))=
      entering (Offset.next p b i) := by decide +revert +kernel

theorem step (p : Phase) (hn : 2≤n) (h : Mark x n (label (entering i)))
    (d : drop x n=slot p b s) :
    steps x 120 (n+186)=(!b) ∧
    steps x 479 (n+714)=request b i ∧
    Mark (steps x 1051) (n+1571) (label (entering (Offset.next p b i))) ∧
    drop (steps x 1051) (n+1571)=s := by
  obtain ⟨k,r,t⟩ := run (i:=i) (s:=tail p s) hn h d
  have v : Offset.Positive.State (steps x 464) (n+702) (request b i) (update b i) := by
    have z : ∀i,encode i=Offset.Positive.encode i := by decide +kernel
    rw [z] at r
    exact r
  rw [tail] at t
  have w := Offset.Positive.signal (by omega) v t
  obtain ⟨m,y⟩ := Offset.Positive.drive (by omega) v t
  obtain ⟨_,a,c⟩ := advance (restore p) (by omega) m y
  rw [recover] at a
  rw [←steps_add] at w
  rw [←steps_add,←steps_add] at a c
  exact ⟨k,w,a,c⟩

end Field.Pair.BoundaryPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
