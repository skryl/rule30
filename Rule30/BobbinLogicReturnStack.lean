import Rule30.BobbinLogicReturnSplit
import Rule30.BobbinLogicReel

/-! A single unary register survives a two-way branch. Every complete
group of five produces one unit. An extra unit chooses the alternative
continuation, then disappears. No second copy is used. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
open Scale (unary)
open Drift (Sends convert)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

def initial : Tape := [4,3,4,4,4,4,4,4,4,3,2,4,1]
def lead : Tape := [3,4,4,4,4,4,4,4,3,2,4,1,0]
def first (b : Bool) : Tape :=
  if b then [1,4,4,4,4,4,1]
  else [0,2,0,3,4,4,1]
def second (b : Bool) : Tape :=
  if b then [3,4,4,4,4,1,1]
  else [2,0,3,4,4,1,1]
def rest (b : Bool) : Tape :=
  if b then [4,3,2,3,0,0,1,2,0,1,2,1,4,2,3,4,4,4,4,3,3,1,1,4,4,4,4,1,2]
  else [1,3,1,3,3,0,3,2,1,3,0,4,4,1,0,4,4,1,3,4,4,4,4,4,4,4,4,4,1]
def target (b : Bool) : Tape :=
  if b then [2,1,1,0,3,1,4,1,1,1,0,4,2,3,4,4,4,4,3,3,3,1,4,4,4,4,1,1,4]
  else [3,1,3,3,0,3,2,1,3,0,4,4,1,0,4,4,1,3,4,4,4,4,4,4,4,4,4,1,4]

def west : Tape := [1,1,0,0,0,0,1,1,1,2,1,1,1,1,0,1,1,1,0,1,1,1,0,0,4,3,1,2,2,2,2,1,3,3,1,0,3,3,1,1,0,2,2,0,0,0,2,2,2,0]
def east : Tape := [0,0,0,1,2,4,4,0,0,3,1,2,3,3,1,0,3,4,1,0,2,2,2,1,1,0,1,2,2,0,3,0,0,0,1,1,1,0,0,0,3,3]

def mode (b : Bool) := if b then early else late

theorem enter (b : Bool) : Sends (first b) west (mode b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem leave (b : Bool) : Sends (mode b) east (second b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

def action (a c : Tape) := west ++ packet a c ++ east

theorem choose (a c : Tape) (b : Bool) :
    Sends (first b) (action a c) (second b) (if b then c else a) := by
  have h : Sends (mode b) (packet a c) (mode b) (if b then c else a) := by
    cases b
    · exact left a c
    · exact right a c
  have r := ((enter b).join h).join (leave b)
  rwa [List.nil_append,List.append_nil] at r

def inlet (b : Bool) := initial ++ first b ++ rest b
def lane (b : Bool) := lead ++ second b ++ target b

def outlet (b : Bool) := (inlet b).tail ++ [4]

theorem group (b : Bool) : Sends (lane b) (unary 5) (lane b) [4] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem extra (b : Bool) : Sends (lane b) (unary b.toNat) (outlet b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem register (b : Bool) (m : Nat) :
    Sends (lane b) (unary (5*m+b.toNat)) (outlet b) (unary m) := by
  have f : Sends (lane b) (unary (5*m)) (lane b) (unary m) := by
    rw [unary,Action.rep.mul]
    exact Scale.copies (group b) m
  have h := f.join (extra b)
  rw [List.append_nil] at h
  rw [unary,Action.rep.add]
  exact h

def carry (b : Bool) (a : Tape) := convert (rest b) (target b) a

def pop (a c : Tape) :=
  convert initial lead (action (carry false a) (carry true c))

theorem code (b : Bool) (a c : Tape) :
    Sends (inlet b) (pop a c) (lane b) (if b then c else a) := by
  have last : Sends (rest b) (if b then carry true c else carry false a)
      (target b) (if b then c else a) := by
    cases b <;> exact Drift.realizes _ _ _ rfl
  exact ((Drift.realizes initial lead _ rfl).thenRun
    (choose (carry false a) (carry true c) b)).thenRun last

theorem read (a c : Tape) (m : Nat) (b : Bool) :
    turns (Scale.start (pop a c) (5*m+b.toNat)) 49=Scale.start (if b then c else a) m := by
  have h := (code b a c).join (register b m)
  have e : 4::outlet b=inlet b++[4] := by cases b <;> rfl
  have s := Scale.closes (p:=4) (q:=4) (i:=inlet b)
    (a:=pop a c++unary (5*m+b.toNat)) (by rw [h.1,e])
  rw [h.2,show (inlet b).length=49 by cases b <;> rfl] at s
  exact s

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
