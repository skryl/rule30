import Rule30.TrackChimeSpindleClock

namespace Rule30.TrackChime.Spindle
open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! The external walking reader still sees the live eight-rule
command sequence on the same row. Its elapsed time and extent are
unbounded. The five-zero detector does not use this reader. -/

open Rotor.Front.Pair.Compass.Queue
open ForwardLoom.Spur
open Walker (Hands)
open TrackTriplet (stream rest)

variable (m : Nat) (b : Bool)

def date (i : Nat) (v : Hands) :=
  period m b * (TrackTriplet.first (word m b)+v.elapsed+skip (3*i) false+
    Cycle.pause (device m b) (3*i))

def look (i : Nat) (v : Hands) :=
  let t := date m b i v
  run (install m b) t ((device m b).tap (3*i+1)+↑t)

def schedule : Nat → Hands
  | 0 => ⟨0,3*(TrackTriplet.init (word m b)).length⟩
  | i+1 =>
    let v := schedule i
    Walker.advance (Latch.table P) i v (look m b i v)

def tick (i : Nat) := date m b i (schedule m b i)
def pin (i : Nat) := (device m b).tap (3*i+1)+↑(tick m b i)
def bit (i : Nat) := run (install m b) (tick m b i) (pin m b i)

theorem capture (i : Nat) :
    look m b i (TrackTriplet.arm P (word m b) i)=stream P (word m b) i := by
  have f : TrackTriplet.first (word m b)+(TrackTriplet.arm P (word m b) i).elapsed=
      launch (3*i) (TrackTriplet.rest P (word m b) i) :=
    (Walker.follows (Latch.table P) (TrackTriplet.init (word m b)) i ((source m b).ongoing i)).1
  rw [look,date,f]
  have e := Cycle.unmask (device m b) (3*i) (TrackTriplet.rest P (word m b) i)
  rw [Fast.Clock.row,Ruler.frame,show (device m b).x=install m b from rfl,
    show (device m b).P=period m b from rfl] at e
  exact e

theorem follows (i : Nat) :
    schedule m b i=TrackTriplet.arm P (word m b) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [schedule]
    rw [ih,capture,←TrackTriplet.valid (source m b)]
    rfl

theorem read (i : Nat) :
    bit m b i=true ↔ High (Latch.initial P (word m b)) i := by
  change look m b i (schedule m b i)=true ↔ _
  rw [follows,capture,TrackTriplet.high]

theorem agreement (m : Nat) (b : Bool) :
    Welcome.seen (install m b) ↔
      ∃i,bit m b i=true ∧ bit m b (i+10)=true ∧ bit m b (i+20)=true := by
  simp only [physical,read,Triple]

end Rule30.TrackChime.Spindle
