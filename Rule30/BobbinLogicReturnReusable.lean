import Rule30.BobbinLogicReturnLatchResult

/-! A test unit that can be written from a single zero. Five copies
yield one zero, a surplus copy changes phase and disappears. Both
registers can be put into the next test's own format. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
open Action (rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def unit : Tape := [3,3,1,3,3,3,1,3,3,3,1,3,3,3,4]

def make : Tape := [4,4,4,4,4,3,4,3,4,4,4,4,4,4,1]
def enter : Tape :=
  [4,4,4,1,1,1,4,4,4,4,4,4,4,1,1,1,0,4,4,4,4,4,4,4,4,1,0,4,4,1,4,4,4,4,4,4,4,3,3,1]
def leave : Tape :=
  [0,1,4,4,1,1,2,4,4,4,4,4,4,4,1,1,1,0,4,4,4,4,4,4,4,4,1,4,4,4,1,1,4,4,4,4,4,4,3,3,2]

def test := [0,1,4]++enter
def reply := [1,2]++leave
def rest : Tape := List.replicate 40 0
def spare (b : Bool) : Tape := [if b then 1 else 0,1,4]++rest

/-- The format of a register at the next instruction boundary. -/
inductive Kind where
  | ordinary
  | active
  | standby (after : Bool)

def word : Kind → Tape
  | .ordinary => [0]
  | .active => unit
  | .standby b => Latch.other b

def route : Kind → Tape
  | .active => make
  | .ordinary => List.replicate 15 0
  | .standby b => List.replicate 14 0++Latch.other b

theorem length (k : Kind) : (route k).length=15 := by
  cases k with
  | standby b => cases b <;> rfl
  | _ => rfl

theorem write (k : Kind) : Sends (route k) [0] (route k) (word k) := by
  apply Reel.sound
  cases k with
  | standby b => cases b <;> decide +kernel
  | _ => decide +kernel

theorem bulk : Sends test (rep unit 5) test [0] := by
  apply Reel.sound
  decide +kernel

theorem release : Sends test unit reply [] := by
  apply Reel.sound
  decide +kernel

theorem recycle (k : Kind) :
    Sends (test++route k) (rep unit 5) (test++route k) (word k) :=
  bulk.thenRun (write k)

theorem active (k : Kind) (n : Nat) :
    Sends (test++route k) (rep unit (5*n+1)) (reply++route k) (rep (word k) n) := by
  rw [Action.rep.back,Action.rep.mul]
  have a := Sends.join (Scale.copies (recycle k) n) (release.thenRun (Sends.empty _))
  rwa [List.append_nil] at a

theorem carry (b : Bool) (k : Kind) (n : Nat) :
    Sends (spare b++route k) (rep (Latch.other b) n) (spare b++route k) (rep (word k) n) := by
  have h : Sends (spare b) (Latch.other b) (spare b) [0] := by
    apply Reel.sound
    cases b <;> decide +kernel
  exact Scale.copies (h.thenRun (write k)) n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
