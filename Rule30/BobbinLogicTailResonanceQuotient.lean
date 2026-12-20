import Rule30.BobbinLogicTailResonanceMemory

/-! A six-high unit acts first as a clock selector. Five copies
preserve both possible timings and later become one retained high.
No separate bit for the selector appears in the installation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient
open Action (rep)
open Drift (Sends)
open Subst
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def unit : Tape := [3,0,0,0,0,0]
def front := Drift.single [1,4,1,1,1,4,0,3,3,1,1,2,2,1,4,1,1,0,0,1,4,4,0,1,0,4,4,3,2,0,0,0,3,0,0]
def rear := Drift.single [2,2,2,3,0,1,1,1,2,1,4,1,0,3,2,0,1,1,4,3,3,3,3,2,0,0,3,3,3,3,0,3,0,0,0,0]++Drift.shifts 4

def inlet (b : Bool) : Tape := if b then [4,3,4,4,4,4,1,4,0,2,1] else
    [4,2,4,3,4,4,1,1]
def path (b : Bool) : Tape := if b then [0,3,4,4,4,4,1,4,0,2,1] else
    [4,2,4,3,4,4,1,1]
def bulk (b : Bool) : Tape := if b then [1,3,1,1,3,2,3,4,1,3,2,4,0,4,0,1,0,1,1,2,0,1,2,2,3,0,1,1] else
    [3,0,0,2,2,4,4,1,1,3,3,0,0,2,4,4,1,3,3,0,2,2,4,1,1]
def extra (b : Bool) : Tape := if b then [] else Drift.shifts 6
def count (n : Nat) (b : Bool) := 5*n+Ramp.label b

theorem enter (b : Bool) :
    Sends (Launch.pulses b) front (inlet b) (extra b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem five (b : Bool) :
    Sends (inlet b) (rep unit 5) (inlet b) (bulk b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem digit (b : Bool) :
    Sends (inlet b) (rep unit (Ramp.label b)) (path b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem leave (b : Bool) :
    Sends (path b) rear (Memory.route b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem divide (n : Nat) (b : Bool) :
    Sends (inlet b) (rep unit (count n b)) (path b) (rep (bulk b) n) := by
  rw [count,rep.add,rep.mul]
  have h : Sends (inlet b) (rep (rep unit 5) n) (inlet b) (rep (bulk b) n) :=
    Fifo.Scale.copies (five b) n
  simpa only [List.append_nil] using h.join (digit b)

def strip (m : Nat) := front++rep unit m++rear

theorem trigger (n : Nat) (b : Bool) :
    Sends (Launch.pulses b) (strip (count n b)) (Memory.route b)
      (extra b++rep (bulk b) n) := by
  simpa only [strip,List.append_nil] using ((enter b).join (divide n b)).join (leave b)

def row (f : Bool → Tape) (m : Nat) :=
  State.mk 4 (Ramp.block f++strip m)
def staged (f : Bool → Tape) (n : Nat) (b : Bool) :=
  State.mk (Memory.cursor b) (f b++(extra b++rep (bulk b) n))

theorem select (f : Bool → Tape) (n : Nat) (b : Bool) :
    turns (row f (count n b)) (Launch.delay b)=staged f n b := by
  have e := (Ramp.fire (b:=b) (k:=Ramp.label b) (by cases b <;> rfl) f).join (trigger n b)
  change Sends (Launch.pulses b) _ _ _ at e
  have r := Fifo.Scale.closes (p:=4) (q:=Memory.cursor b) (i:=Launch.pulses b)
    (a:=Ramp.block f++strip (count n b)) (by rw [e.1];cases b <;> rfl)
  rw [e.2,show (Launch.pulses b).length=Launch.delay b from Ramp.span _] at r
  exact r

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient
