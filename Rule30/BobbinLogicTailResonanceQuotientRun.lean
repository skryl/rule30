import Rule30.BobbinLogicTailResonanceQuotient

/-! The same unit count that triggers the program leaves its quotient
available for the next operation. All constants in both control words
are independent of the input count. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient
open Action (rep)
open Drift (Sends convert realizes)
open Mirror.Latch (writeState state)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def track (b : Bool) : Tape := if b then [1,2,1,0,0,2,1,3,4,2,3,4,4,4,4,3,3,1,1,4,4,4,3,3,0] else
    [1,4,4,0,1,0,3,1,1,2,4,4,1,0,4,4,1,3,4,4,4,4,4,4,4,4,3,3,3]
def before (b : Bool) := ((if b then 1 else 0) : Digit)::(track b).tail
def control (b : Bool) := Memory.cursor b::(track b).take ((track b).length-1)
def terminal (b : Bool) : Digit := if b then 0 else 3
def program (g : Bool → Tape) (b : Bool) := convert (control b) (before b) (g b)
def duration (b : Bool) : Nat := if b then 36 else 37

theorem transform (b : Bool) :
    Sends (track b) (bulk b) (track b) [2] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem shed (b : Bool) :
    Sends (before b) (extra b) (track b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem normalize (g : Bool → Tape) (n : Nat) (b : Bool) :
    turns (staged (program g) n b) (track b).length =
      ⟨terminal b,g b++Memory.data n⟩ := by
  have a : Sends (control b) (program g b) (before b) (g b) :=
    realizes _ _ _ (by cases b <;> rfl)
  have z : Sends (track b) (rep (bulk b) n) (track b) (Memory.data n) :=
    Fifo.Scale.copies (transform b) n
  have y := a.join ((shed b).join z)
  have k := Fifo.Scale.closes (p:=Memory.cursor b) (q:=terminal b) (i:=control b)
    (a:=program g b++(extra b++rep (bulk b) n)) (by rw [y.1]; cases b <;> rfl)
  rw [y.2,List.nil_append,show (control b).length=(track b).length by cases b <;> rfl] at k
  exact k

def input (g : Bool → Tape) (m : Nat) :=
  Energy.literal 4 (row (program g) m).ones

theorem run (g : Bool → Tape) (n : Nat) (b : Bool) :
    turns (scan 0 (input g (count n b))) (duration b) =
      ⟨terminal b,g b++Memory.data n⟩ := by
  rw [input,Energy.install,show duration b=Launch.delay b+(track b).length by cases b <;> rfl,
    turns.add]
  change turns (turns (row (program g) (count n b)) _) _=_
  rw [select,normalize]

theorem binary (g : Bool → Tape) (n : Nat) (b : Bool) :
    let x := input g (count n b)
    read x (stamp x (duration b))=⟨terminal b,g b++Memory.data n⟩ := by
  dsimp only
  rw [Fifo.exact,run]

theorem halt (g : Bool → Tape) (n : Nat) (b : Bool) :
    (∃t,line source (input g (count n b)) t=[]) ↔
      drains ⟨terminal b,g b++Memory.data n⟩ := by
  rw [Fifo.halt,Depth.drop _ (duration b),run]

def issue (s : Bool → State) (b : Bool) := writeState (terminal b) (s b)
theorem execute (s : Bool → State) (n : Nat) (b : Bool) :
    let x := input (issue s) (count n b)
    read x (stamp x (duration b+1))=Memory.update (s b) n := by
  dsimp only
  rw [Fifo.exact,turns,run]
  change send (terminal b) (writeState (terminal b) (s b)++Memory.data n)=_
  rw [send.append,state,Memory.output]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient
