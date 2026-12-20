import Rule30.BobbinLogicReturnCallsBase25
import Rule30.BobbinLogicTailPair

/-! A second base-25 alphabet. The first division distinguishes
a one from the other two cases. The second distinguishes zero
from an empty input. At the end a 2-sweep wait can repeat freely. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

abbrev Mode := Option Bool

def weight (b : Bool) : Nat := if b then 4 else 5

def count : Mode → Nat → Nat
  | some b,x => 25*x+weight b
  | none,_ => 0

def leading : Mode → Tape
  | some false => [0,2,4,0,1,4,4,1,4,0,2,2,1,1,1,2,4,4,4,4,1,1,3,2,0,4,1,3,0,2,0,4,4,4,1,0,1,3,1,4,1,0,4,4]
  | some true => [0,0,4,4,1,0,0,3,2,0,3,4,0,0,1,0,4,1,2,4,4,3,0,3,0,4,1,3,0,2,0,4,4,4,1,0,1,3,1,4,1,0,4,4]
  | none => [0,2,4,0,1,4,4,1,4,0,2,2,1,1,1,2,4,4,4,4,1,1,3,0,3,4,1,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def trail : Mode → Tape
  | some false => [0,2,4,0,1,4,4,1,4,0,2,2,1,1,1,2,4,4,4,4,1,1,0,3,1,1,2,0,0,2,0,4,4,4,1,1,1,3,1,4,1,0,4,4]
  | some true => [3,3,4,4,1,2,0,2,0,0,2,2,0,0,1,0,4,1,2,4,4,3,2,3,2,1,2,0,0,2,0,4,4,4,1,1,1,3,1,4,1,0,4,4]
  | none => [0,2,4,0,1,4,4,1,4,0,2,2,1,1,1,2,4,4,4,4,1,1,3,0,3,4,1,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def final : Mode → Digit
  | some _ => 1
  | none => 0

def wait (q : Nat) := rep [0,0] q
def duration (q : Nat) := 45+2*q
def input (m : Mode) (q : Nat) := leading m ++ wait q ++ [final m]
def output (m : Mode) (q : Nat) := trail m ++ wait q ++ [final m]
def exit (m : Mode) (q : Nat) := (leading m).tail ++ wait q ++ [final m,0]

theorem closed (m : Mode) (q : Nat) : 0::exit m q=input m q++[0] := by
  rw [exit,input,List.append_assoc (leading m++wait q)]
  cases m with
  | none => rfl
  | some b => cases b <;> rfl

theorem waitSize (q : Nat) : (wait q).length=2*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [wait,Action.rep,List.length_append,←wait,ih]
    simp;omega

theorem size (m : Mode) (q : Nat) : (input m q).length=duration q := by
  have h : (leading m).length=44 := by
    cases m with
    | none => rfl
    | some b => cases b <;> rfl
  rw [input,List.length_append,List.length_append,h,waitSize,duration]
  simp;omega

def firstPath (b : Bool) := (trail (some b)).take 22
def nextPath (b : Bool) := (trail (some b)).drop 22
def middle (b : Bool) : Tape := if b then [0,3,0,3,0,4] else [0,1,3,4,0,3]
def resting : Tape := [1,0,1,2,1,0,1,2,1,1,2,1]

theorem head (b : Bool) :
    Sends (leading (some b)) (rep block (weight b)) (trail (some b)) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem first (b : Bool) :
    Sends (firstPath b) (rep block 5) (firstPath b) (middle b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem second (b : Bool) :
    Sends (nextPath b) (rep (middle b) 5) (nextPath b) resting := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem steady (q : Nat) : Sends (wait q) resting (wait q) resting := by
  induction q with
  | zero => exact ⟨rfl,rfl⟩
  | succ q ih =>
    have h : Sends [0,0] resting [0,0] resting := ⟨rfl,rfl⟩
    exact h.thenRun ih

theorem finish : Sends [1] resting [1] block := ⟨rfl,rfl⟩

theorem group (b : Bool) (q : Nat) :
    Sends (output (some b) q) (rep block 25) (output (some b) q) block := by
  have h : Sends (firstPath b) (rep (rep block 5) 5) (firstPath b)
      (rep (middle b) 5) := Scale.copies (first b) 5
  have j := ((h.thenRun (second b)).thenRun (steady q)).thenRun finish
  rw [firstPath,nextPath,List.take_append_drop,←Action.rep.mul] at j
  exact j

theorem pop (m : Mode) (q x : Nat) :
    Sends (input m q) (rep block (count m x)) (output m q)
      (rep block (if m.isSome then x else 0)) := by
  cases m with
  | none => exact Sends.empty _
  | some b =>
    have u := ((head b).thenRun (Sends.empty (wait q))).thenRun (Sends.empty [1])
    rw [count,Nat.add_comm,Action.rep.add,Action.rep.mul]
    exact u.join (Scale.copies (group b q) x)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch
