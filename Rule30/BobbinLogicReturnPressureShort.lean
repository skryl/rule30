import Rule30.BobbinLogicReturnPressure
import Rule30.BobbinLogicTailAdapter

/-! A single division by five reads a binary digit in the population
of 230022. Both data choices and the empty case have the same clock.
Each pair of inserted zeros adds two sweeps to all three branches. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Short
open Drift (Sends)
open Action (rep)
open Tail (idle shifts)
abbrev Mode := Tail.Triple.Mode
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

def unit : Tape := [2,3,0,0,2,2]
def digit (b : Bool) : Nat := if b then 2 else 1

theorem mass : Tail.Pulse.profile unit=⟨1,[1,1,1,2,2]⟩ := by decide +kernel

def start : Mode → Tape
  | some false => [3,2,4,3,3,1,2,4,0,0,1,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,2,4,4,4,1,0,4,4,4,1,1]
  | some true => [3,3,4,1,3,2,0,2,4,3,4,2,1,2,3,4,4,4,4,4,4,1,2,4,4,4,4,4,1,0,0,0,0,0]
  | none => [3,1,0,2,2,4,0,0,1,1,4,0,2,2,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

def active : Mode → Tape
  | some false => [4,2,4,3,0,2,4,1,1,2,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,1,1,3,4,4,4,1,0,4,4,4,1,1]
  | some true => [0,3,4,1,1,0,3,0,0,4,1,4,1,4,3,1,4,4,4,4,4,1,0,4,4,4,4,4,1,1,0,0,0,0]
  | none => [3,1,0,2,2,4,0,0,1,1,4,0,2,2,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

def finish : Mode → Tape
  | some false => [0,4,0]
  | some true => [1,4,4,4,1,0,0]
  | none => []

def grow : Tape := [3,4,4,2,4,4,4,3,4,3,4,4,4,4,3,3,4,4,1,1,0]

def rest (b : Bool) : Tape :=
  if b then [0,1,0,1,1,0,1,2,0,1] else [0,1,1,2,2]

def delay (q : Nat) : Tape := List.replicate (2*q) 0
def input (m : Mode) (q : Nat) := start m ++ delay q ++ finish m
def output (m : Mode) (q : Nat) := active m ++ delay q ++ finish m
def exit (m : Mode) (q : Nat) := (start m).tail ++ delay q ++ finish m ++ [3]

theorem duration (m : Mode) (q : Nat) : (input m q).length=41+2*q := by
  have a : (start m).length+(finish m).length=41 := by
    cases m with
    | none => rfl
    | some b => cases b <;> rfl
  simp only [input,delay,List.length_append,List.length_replicate]
  omega

theorem closed (m : Mode) (q : Nat) :
    3::exit m q=input m q++[3] := by
  cases m with
  | none => rfl
  | some b => cases b <;> rfl

theorem head (b : Bool) :
    Sends (start (some b)) (rep unit (digit b)) (active (some b)) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem body (b : Bool) :
    Sends (active (some b)) (rep unit 5) (active (some b)) (rest b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem pause (b : Bool) (q : Nat) : Sends (delay q) (rest b) (delay q) (rest b) := by
  induction q with
  | zero => exact ⟨rfl,rfl⟩
  | succ q ih =>
    have a : Sends [0,0] (rest b) [0,0] (rest b) := by cases b <;> exact ⟨rfl,rfl⟩
    rw [delay,Nat.mul_succ]
    exact a.thenRun ih

theorem back (b : Bool) :
    Sends (finish (some b)) (rest b) (finish (some b)) unit := by
  apply Reel.sound
  cases b <;> decide +kernel

def count : Mode → Nat → Nat
  | none,_ => 0
  | some b,x => 5*x+digit b

theorem pop (m : Mode) (q x : Nat) :
    Sends (input m q) (rep unit (count m x)) (output m q)
      (rep unit (if m.isSome then x else 0)) := by
  cases m with
  | none => exact Sends.empty _
  | some b =>
    have z := ((body b).thenRun (pause b q)).thenRun (back b)
    have a := ((head b).thenRun (Sends.empty (delay q))).thenRun (Sends.empty (finish (some b)))
    rw [count,Nat.add_comm,rep.add,rep.mul]
    exact a.join (Scale.copies z x)

def window : Mode → Nat → Nat → Tape
  | some _,q,n => shifts n ++ idle (28+2*q-37*n)
  | none,q,_ => idle (7+2*q) ++ grow

def passive (m : Mode) (q n : Nat) := Tail.Triple.path m ++ window m q n

def spare : Mode → Nat → Nat → Tape
  | none,_,y => rep unit y
  | some _,n,y => Reel.ticks 2 (5^n*y)

theorem transfer : Sends grow [2] grow unit := by
  apply Reel.sound
  decide +kernel

theorem push (m : Mode) (q n y : Nat) :
    Sends (passive m q n) (Reel.ticks 2 y) (passive m q n) (spare m n y) := by
  cases m with
  | none => exact Scale.copies ((Tail.Triple.through none).thenRun
        ((Tail.fixed (7+2*q)).thenRun transfer)) y
  | some b =>
    have t := (Tail.scaled n).thenRun (Reel.copies (Tail.fixed (28+2*q-37*n)) (5^n))
    rw [spare,Reel.ticks,Reel.ticks,rep.mul]
    exact Scale.copies ((Tail.Triple.through (some b)).thenRun t) y

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Short
