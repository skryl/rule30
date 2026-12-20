import Rule30.GridRevisitClockRailParityQuintOpen
import Rule30.GridRevisitClockRailParityQuintShut
import Rule30.LampStopQuintDigitDown

/-!
Move from a parity marker into a ten-marker register with a digit
and a bit, then back from digit zero. Both directions preserve the
entire count and leave an arbitrary continuation. The exit inverts
the bit. Digit steps can run in between on the same orbit.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Quint
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
open Rule30.LampStop.Quint
set_option maxHeartbeats 25000000
set_option maxRecDepth 16000

def inPath (b : Bool) := if b then OpenHigh.proofPath else OpenLow.proofPath
def outPath (b : Bool) := if b then ShutHigh.proofPath else ShutLow.proofPath

theorem inCheck (b : Bool) : Forward.inspect openClock (Digit.lead 4 b)
    (inPath b) openBits 0 pulse (Turn.lead b)=true := by
  cases b
  · exact OpenLow.checked
  exact OpenHigh.checked

theorem outCheck (b : Bool) : Forward.inspect shutClock (Turn.lead (!b))
    (outPath b) shutBits 3 pulse (Digit.lead 0 b)=true := by
  cases b
  · exact ShutLow.checked
  exact ShutHigh.checked

def head := Twin.past openClock 348
def foot := Twin.past shutClock 102
def enter (s : Tape) := Rec.concat openBits.testBit 499 (Repeat.unscan head s)
def leave (s : Tape) := Rec.concat shutBits.testBit 147 (Repeat.unscan foot s)

theorem introPhase : Digit.Rotation openClock 348 head := by
  constructor <;> decide +kernel

theorem exitPhase : Digit.Rotation shutClock 102 foot := by
  constructor <;> decide +kernel

variable {x s : Tape} {n i : Nat} {b : Bool}

theorem start (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    (d : drop x n=enter s) :
    Digit.Ready (steps x 348) (n+499) i 4 b ∧ drop (steps x 348) (n+499)=s := by
  obtain ⟨w,e⟩ := Stage.unpack d
  have l : Forward.length (inPath b)=499 := by cases b <;> rfl
  have u : Forward.gain (inPath b)=361 := by cases b <;> rfl
  have t := Primed.advance (k:=i) hn (inCheck b) h (by rw [l]; exact w)
  rw [l,u,show 15*i+0+361=348+Digit.delay i 4 by
    change 15*i+0+361=348+(15*i+13);omega] at t
  obtain ⟨a,g⟩ := introPhase.shift t
  exact ⟨a,by rw [Repeat.before,g,e,Repeat.packed]⟩

theorem finish (hn : 2≤n) (h : Digit.Ready x n i 0 b)
    (d : drop x n=leave s) :
    Primed (steps x 102) (n+147) pulse (15*i) (Turn.lead (!b)) ∧
      drop (steps x 102) (n+147)=s := by
  obtain ⟨w,e⟩ := Stage.unpack d
  have l : Forward.length (outPath b)=147 := by cases b <;> rfl
  have u : Forward.gain (outPath b)=99 := by cases b <;> rfl
  have t := Primed.advance (k:=i) hn (outCheck b) h (by rw [l]; exact w)
  rw [l,u,show 15*i+3+99=102+15*i by omega] at t
  obtain ⟨a,g⟩ := exitPhase.shift t
  exact ⟨a,by rw [Repeat.before,g,e,Repeat.packed]⟩

end Rule30.Grid.Revisit.ClockRail.Parity.Quint
