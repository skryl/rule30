import Rule30.BobbinLogicTailMirrorLatch

/-! A bit controls an unbounded unary population through complementary
signals. Both control words disappear. The population and its terminal
zero preserve their format, with two extra ones on a true command. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def before : Tape := [3,0,0,4,4,1,1,2]
def after : Tape := [3,2,4,1,2,0,4,4]
def path : Bool → Tape
  | false => [0,0,0,0,0,1,0,4]
  | true => [4,3,0,1,4,4,4,4]

def west : Tape := [0,3,0,1,2,1,0,2,4,2,1,4,0,1,4,3,4,4,3,3,3,3,2,2,2,2]
def east : Tape := [2,3,3,1,2,2,0,1,2,2,2,1,0,2,3,1,2,0]

def register (n : Nat) := List.replicate n (1:Digit)++[0]
def plus (a : Bool) (n : Nat) := if a then n+2 else n

theorem enter (a : Bool) : Sends before (rail (!a)++west) (path a) [] := by
  apply Reel.sound
  cases a <;> decide +kernel

theorem exit (a : Bool) : Sends (path a) (east++rail a) after [] := by
  apply Reel.sound
  cases a <;> decide +kernel

theorem increment (a : Bool) (n : Nat) :
    Sends (path a) (register n) (path a) (register (plus a n)) := by
  induction n with
  | zero =>
    apply Reel.sound
    cases a <;> decide +kernel
  | succ n ih =>
    have f : Sends (path a) [1] (path a) [1] := by cases a <;> exact ⟨rfl,rfl⟩
    have z (n : Nat) : register (n+1)=[1]++register n := by
      rw [register,List.replicate_succ];rfl
    rw [z,show plus a (n+1)=plus a n+1 by cases a <;> rfl,z]
    exact f.join ih

theorem update (a : Bool) (n : Nat) :
    Sends before ((rail (!a)++west)++register n++(east++rail a)) after
      (register (plus a n)) := by
  simpa using ((enter a).join (increment a n)).join (exit a)

def leftIn : Tape := [4,1,2,4,0,4,4,3,3,2,0,1]
def leftOut : Tape := [4,1,0,4,0,0,4,3,3,0,1,1]
def rightIn : Tape := [4,0,0,1,2,3,4,4,4,1,0,2]
def rightOut : Tape := [4,0,0,1,0,3,0,4,4,1,2,3]
def quiet : Tape := List.replicate 12 0

theorem leftBit (a : Bool) : Sends leftIn (cell a) leftOut (rail (!a)) := by
  apply Reel.sound
  cases a <;> decide +kernel

theorem rightBit (a : Bool) : Sends rightIn (cell a) rightOut (rail a) := by
  apply Reel.sound
  cases a <;> decide +kernel

theorem keep (n : Nat) : Sends quiet (register n) quiet (register n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have a : Sends quiet [1] quiet [1] := ⟨rfl,rfl⟩
    rw [register,List.replicate_succ]
    exact a.join ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
