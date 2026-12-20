import Rule30.BobbinLogicReturnCyclerDoublerPilot

/-! Two regenerated words interact with one repeated clock. The
incoming command is a live displacement by zero or two. The words
written onto the queue are immediately available as the next register. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Mix
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 2500000

def path (i : Digit) : Tape := i::Doubler.middle.tail
def address (b : Bool) : Digit := if b then 2 else 0

def letter : Bool → Tape
  | false => rep Doubler.unit 5
  | true => rep Doubler.unit 4 ++ Doubler.sample ++ Doubler.unit

def bank (w : List Bool) := w.flatMap letter

def emit : Bool → Bool → List Bool
  | false,false => [false,true]
  | false,true  => [false,true,true]
  | true,false  => [true,false]
  | true,true   => [true,false,false]

def applyTo (b : Bool) (w : List Bool) := w.flatMap (emit b)

theorem hit (i : Digit) :
    Sends (path i) Doubler.sample (path i)
      (if i=1 then letter false else if i=4 then letter true else []) := by
  apply Reel.sound
  decide +revert +kernel

theorem test (i : Digit) :
    Sends (path i) Doubler.unit (path (i+1))
      (if i=1 then letter false else if i=4 then letter true else []) := by
  have a : Sends (path i) [3] (path (i+1)) [] :=
    (Sends.row (show send i [3]=⟨i+1,[]⟩ from rfl)).thenRun (Sends.empty _)
  have e := (hit i).join a
  rwa [List.append_nil] at e

theorem localStep (b x : Bool) :
    Sends (path (address b)) (letter x) (path (address b)) (bank (emit b x)) := by
  have first (i : Digit) :=
    ((test i).join (test (i+1))).join ((test (i+1+1)).join (test (i+1+1+1)))
  cases b <;> cases x
  · exact (first 0).join (test 4)
  · exact ((first 0).join (hit 4)).join (test 4)
  · exact (first 2).join (test 1)
  · exact ((first 2).join (hit 1)).join (test 1)

theorem parallel (b : Bool) (w : List Bool) :
    Sends (path (address b)) (bank w) (path (address b)) (bank (applyTo b w)) := by
  induction w with
  | nil => exact Sends.empty _
  | cons x w ih =>
    change Sends _ (letter x++bank w) _ (bank (emit b x++applyTo b w))
    rw [show ∀u v, bank (u++v)=bank u++bank v from fun _ _ => List.flatMap_append]
    exact (localStep b x).join ih

def west (b : Bool) := rep Doubler.unit (address b).val
def east (b : Bool) := rep Doubler.unit (5-(address b).val)

def step (b : Bool) (w : List Bool) :=
  (if b then [false] else []) ++ applyTo b w ++ (if b then [true] else [false,true])

theorem enter (b : Bool) :
    Sends Doubler.middle (west b) (path (address b)) (bank (if b then [false] else [])) := by
  cases b
  · exact Sends.empty _
  · exact (test 0).join (test 1)

theorem leave (b : Bool) :
    Sends (path (address b)) (east b) Doubler.middle (bank (if b then [true] else [false,true])) := by
  have a := ((test 2).join (test 3)).join (test 4)
  cases b
  · exact ((test 0).join (test 1)).join a
  · exact a

theorem advance (b : Bool) (w : List Bool) :
    Sends Doubler.middle (west b++bank w++east b) Doubler.middle (bank (step b w)) := by
  have e := ((enter b).join (parallel b w)).join (leave b)
  have a (u v : List Bool) : bank (u++v)=bank u++bank v := List.flatMap_append
  rw [step,a,a]
  exact e

def readCount (w : List Bool) := w.length+(w.filter (·==true)).length

theorem finishOne (x : Bool) :
    Sends (Doubler.path 0) (letter x) (Doubler.path 0) (rep Doubler.gate (if x then 2 else 1)) := by
  cases x
  · exact Doubler.ring 0
  · exact (((((Doubler.pass 0).join (Doubler.pass 1)).join (Doubler.pass 2)).join
      (Doubler.pass 3)).join (Doubler.analyze 4)).join (Doubler.pass 4)

theorem finish (w : List Bool) :
    Sends (Doubler.path 0) (bank w) (Doubler.path 0) (rep Doubler.gate (readCount w)) := by
  induction w with
  | nil => exact Sends.empty _
  | cons x w ih =>
    have a : readCount (x::w)=(if x then 2 else 1)+readCount w := by
      cases x <;> simp [readCount] <;> omega
    rw [a,Action.rep.add]
    exact (finishOne x).join ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Mix
