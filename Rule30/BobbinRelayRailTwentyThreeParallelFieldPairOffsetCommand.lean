import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairOffsetRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One phase-dependent cleanup after the fixed head realizes the block recognizer transition. The common strip does not inspect either the count or the previous mode.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Offset
open Link

variable {x s : Tape} {n : Nat} {b : Bool} {i : Fin 4}

def next (p : Phase) (b : Bool) (i : Mode) :=
  Fifo.Return.Calls.Tail.Boundary.Four.table p b i

def inverse : Bits → Mode
  | (false,false) => 0
  | (true,false) => 1
  | (true,true) => 2
  | (false,true) => 3

def cleanup (p : Phase) : Table := fun q => encode (next p false (inverse q))

theorem selection (p : Phase) (b : Bool) (i : Mode) :
    cleanup p (target b i)=encode (next p b i) := by decide +revert +kernel

def command (p : Phase) (s : Tape) := load (Pair.instruction (cleanup p) s)

theorem step (p : Phase) (hn : 2≤n) (h : State x n b i) (d : drop x n=command p s) :
    steps x 2 (n+1)=(b && decide (i=0)) ∧ steps x 15 (n+10)=b ∧
    Mark (steps x 618) (n+903) (label (encode (next p b i))) ∧ drop (steps x 618) (n+903)=s := by
  rw [command] at d
  obtain ⟨a,g⟩ := observe hn h d
  obtain ⟨m,e⟩ := drive hn h d
  obtain ⟨_,u,w⟩ := advance (cleanup p) (by omega) m e
  rw [selection,←steps_add] at u
  rw [←steps_add] at w
  exact ⟨a,g,u,w⟩

end Offset

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
