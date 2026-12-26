import Rule30.BobbinLogicTailTrioLatch

/-! The active payload grows from 17 labels to 57. Its outgoing
history disagrees with the idle history. Let the two histories
feed back into the rear cursor. They select different rows of a
common three-way controller and close at the same date. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback
open Drift (Sends convert realizes)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

def cold : Tape := [2,2,2,2,2,0,2,2,2,0,2,0,2,0,2,0,0]
def hot : Tape :=
  [3,3,2,3,3,3,1,3,3,2,3,3,3,4,3,3,1,3,3,2,3,3,3,4,3,3,4,3,3,4,3,3,1,3,3,2,3,3,2,3,3,4,3,3,3,4,3,3,3,4,3,3,1,3,3,3,1]

def body (b : Bool) := if b then cold else hot
def mark (b : Bool) := cell b (body b)

theorem grow (b : Bool) :
    Sends (probe b true) cold (probe b true) (body b) := by
  apply Reel.sound
  decide +revert +kernel

theorem trigger (b : Bool) :
    Sends (mode b) (wrapped true cold) (mode b) (mark b) :=
  advance b true (grow b)

theorem wait (w : Word) :
    Sends (trace w) (mark true) (trace w) (mark true) := by
  let v : Word := [false,true,true,true,true,true,false,true,true,true,false,
    true,false,true,false,true,false,false,true]
  have a : mark true=v.map code := by decide +kernel
  rw [a]
  exact preserve _ _

def slot (b : Bool) : Site := if b then 2 else 1
def readout (b : Bool) : Tape := if b then [2,2,2,0,1,0,0] else [1,1,1,3,3,0,0]
def settle (b : Bool) : Tape := if b then [2,0,3,3,3,2,1] else [1,1,4,0,3,3,4]
def aim (b : Bool) : Tape :=
  if b then [4,3,3,2,0,0,1,1,2,3,1] else [0,1,3,0,3,2,2,0,3,0,0]
def tailRoute (b : Bool) : Tape :=
  if b then [2,0,2,1,1,4,0,1,0,0,0] else [1,4,1,0,3,1,1,0,0,0,0]
def path (b : Bool) : Tape :=
  if b then [0,2,2,0,3,3,3,2,1,2,0,2,1,1,4,0,1,0,0]
  else [0,2,1,1,4,0,3,3,4,1,4,1,0,3,1,1,0,0,0]
def restore : Tape := [2,2,0,3,3,1,1,3,4,1,4,3,1,1,1,0,0,0,0,2,1,2,2,3]

theorem disassemble (b : Bool) :
    Sends (path b) (mark b) (0::(readout b ++ aim b)) [] ∧
    Sends (readout b) [0] (pulse (slot b)) [] ∧
    Sends (pulse (slot b)) restore (settle b) [] := by
  refine ⟨?_,?_,?_⟩ <;> apply Reel.sound <;> decide +revert +kernel

def arm (f : Bool → Tape) (i : Site) :=
  let b := decide (i=2)
  convert (aim b) (tailRoute b) (f b)

def reader (f : Bool → Tape) :=
  convert [0] [2] ([0] ++ select (arm f) ++ restore)

theorem respond (f : Bool → Tape) (b : Bool) :
    Sends (0::(readout b ++ aim b)) (reader f)
      (2::(settle b ++ tailRoute b)) (f b) := by
  obtain ⟨_,x,y⟩ := disassemble b
  have q := choose (slot b) (arm f)
  rw [arm,show decide (slot b=2) = b by cases b <;> decide] at q
  have l : (aim b).length=(tailRoute b).length := by cases b <;> rfl
  have j := q.thenRun (realizes _ _ _ l)
  have z := ((x.thenRun (Sends.empty _)).join j).join (y.thenRun (Sends.empty _))
  rw [List.nil_append,List.append_nil] at z
  exact (realizes [0] [2] _ rfl).thenRun z

theorem readMark (f : Bool → Tape) (b : Bool) :
    turns (board (mark b ++ reader f) 0) 19 = board (f b) 0 := by
  have g := (disassemble b).1.join (respond f b)
  have e : 0::2::(settle b ++ tailRoute b) = path b ++ [0] := by cases b <;> rfl
  have z := Scale.closes (p:=0) (q:=0) (i:=path b)
    (a:=mark b ++ reader f) ((congrArg (List.cons 0) g.1).trans e)
  rw [show (path b).length=19 by cases b <;> rfl] at z
  exact z.trans (congrArg (fun v => (⟨0,v⟩ : State)) g.2)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch.Feedback
