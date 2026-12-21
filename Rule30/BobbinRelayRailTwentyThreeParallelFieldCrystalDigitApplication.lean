import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDigitGateRun
import Rule30.GridRevisitVisitQuadPulseBeatMeetConvert

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An arbitrary live Q count drives a digit operation and then a gate on that digit and the next quotient bit. The sample is timed relative to exhaustion.
-/

namespace Field.Crystal.Digit
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Gate
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

def program (q : Which) (f : Fn) (s : Tape) :=
  Reset.setup (Digit.load q (Rec.concat (word f).testBit 20 s))

def answer (q : Which) (f : Fn) (i : Nat) := value f (odd (i/4)) (bit q i)
def duration (q : Which) (i : Nat) := 240+delay q+(48*(i/4)+108)
def location (q : Which) (n : Nat) := n+354+width q+19

variable {q : Which} {f : Fn} {b : Bool}

theorem programRun (hn : 2≤n) (h : Running x n i b) (d : drop x n=program q f s) :
    steps x (duration q i) (location q n)=answer q f i := by
  obtain ⟨p,t⟩ := Reset.convert hn h d
  obtain ⟨u,r⟩ := launch (by omega : 2≤n+354) (i:=i) p t
  have l : Window (steps (steps x 240) (delay q)) (n+354+width q) 20 (word f).testBit := by
    intro j hj
    change drop (steps (steps x 240) (delay q)) (n+354+width q) j=_
    rw [r,Rec.concat,if_pos hj]
  rw [duration,steps_add,steps_add x 240 (delay q)]
  exact run (by omega) u l

def init (q : Which) (f : Fn) (i : Nat) := Machine.Fixed.load i false (program q f empty)
def endRay (q : Which) (i : Nat) := location q (16+56*i)
def clip (q : Which) (f : Fn) (i : Nat) :=
  Rec.concat (init q f i) (endRay q i+1) empty
def row (q : Which) (f : Fn) (i : Nat) := RingScan.row (clip q f i)

theorem finite (q : Which) (f : Fn) (i : Nat) (z : Int)
    (l : z< -↑(endRay q i) ∨ 0<z) : row q f i z=false := by
  rw [row,RingScan.row]
  split
  · rfl
  rw [clip,Rec.concat,if_neg (by omega)]
  rfl

theorem physical (q : Which) (f : Fn) (i : Nat) :
    Rule30.run (row q f i) (duration q i) (↑(duration q i)-↑(endRay q i))=answer q f i := by
  have h : ∀j<endRay q i+1,clip q f i j=init q f i j := fun _ l => if_pos l
  have m := Machine.Fixed.tickSame h (duration q i) (endRay q i) (by omega)
  obtain ⟨p,u⟩ := Machine.Fixed.launch i false (program q f empty)
  have g : steps (init q f i) (duration q i) (endRay q i)=answer q f i :=
    programRun (q:=q) (f:=f) (n:=16+56*i) (s:=empty) (by omega) p u
  have y := congrFun (run_eq (clip q f i) (duration q i)) (endRay q i)
  rw [m,g] at y
  simpa only [row,RingScan.atTime,Cascade.frame,Int.zero_add] using y

end Gate

end Field.Crystal.Digit

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
