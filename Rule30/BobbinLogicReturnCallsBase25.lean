import Rule30.BobbinLogicReturnCallsBus

/-! Two successive divisions by five, with the low bit deciding
the intermediate word. At sweep 24 the two formats coincide and
the remainder of the return can use a common 21-sweep history. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25
open Action (rep)
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

def block : Tape := [3,1,3,2,3,1,3,2,3,3,2,3]
def merged : Tape := [3,0,4,0,1,3,4,1,2,1,0,1,2,4,1,2,3,2,1,1,3,4,0,2,3]
def digit (b : Bool) : Nat := if b then 1 else 2

def initial (b : Bool) : Tape :=
  if b then [1,2,4,4,1,1,4,1,1,4,1,1,0,0,1,0,4,1,1,4,4,3,0,3]
  else [1,4,4,0,1,4,4,1,0,2,0,1,4,0,1,0,4,4,4,4,1,4,2,2]

def signal (b : Bool) : Tape :=
  if b then [3,3,4,4,1,2]
  else [0,2,4,0,1,4]

def internal (b : Bool) : Tape :=
  if b then [0,2,0,0,2,2,0,0,1,0,4,1,2,4,4,3]
  else [4,1,4,0,2,2,1,1,1,2,4,4,4,4,1,1]

def bridge (b : Bool) : Tape :=
  if b then [0,3]
  else [3,2]

def state (b : Bool) : Tape :=
  if b then [0,3,0,3,0,4]
  else [0,1,3,4,0,3]

def restore : Tape := [0,4,1,3,0,2,0,4,4,4,1,0,1,3,1,4,1,0,4,4,1]

def active (b : Bool) := signal b ++ internal b ++ bridge b

theorem head (b : Bool) : Sends (initial b) (rep block (digit b)) (active b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem first (b : Bool) :
    Sends (signal b++internal b) (rep block 5) (signal b++internal b) (state b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem second (b : Bool) :
    Sends (bridge b) (rep (state b) 5) (bridge b) merged := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem converge (b : Bool) : Sends (active b) (rep block 25) (active b) merged := by
  rw [show 25=5*5 by rfl,Action.rep.mul]
  have h : Sends (signal b++internal b) (rep (rep block 5) 5)
      (signal b++internal b) (rep (state b) 5) := Scale.copies (first b) 5
  exact h.thenRun (second b)

theorem pop (b : Bool) (n : Nat) :
    Sends (initial b) (rep block (25*n + digit b)) (active b) (rep merged n) := by
  rw [Nat.add_comm,Action.rep.add,Action.rep.mul]
  exact (head b).join (Scale.copies (converge b) n)

theorem back : Sends restore merged restore block := by
  apply Reel.sound
  decide +kernel

theorem bulk (b : Bool) (n : Nat) :
    Sends (initial b++restore) (rep block (25*n + digit b))
      (active b++restore) (rep block n) := by
  have h : Sends restore (rep merged n) restore (rep block n) := Scale.copies back n
  exact (pop b n).thenRun h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25
