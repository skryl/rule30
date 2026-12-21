import Rule30.BobbinLogicReturnCyclerTwinDuo

/-! A stack of input bits and a separate live bank in the five-rule
source. Each stack constructor uses the same substitution of its tail.
There is no parameter for the number of machine steps. The stack
encoding grows exponentially with the number of input bits. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def numeral (b : Bool) : Digit := if b then 2 else 1
def bank (v : Word) : Tape := v.map numeral

def change : Bool → Bool → Word
  | false,false => [false]
  | false,true => [false,true]
  | true,false => [true,false]
  | true,true => [true]

def phases : Bool → Tape
  | false => [0,0,4,4,4]
  | true => [0,4,4,4,0]

def inner : Tape := [0,0,0,1,0]

def front : Bool → Tape
  | false => [3,1,0,0,3,3,4,0,0,4,1,1,0,0,3,1,3]
  | true  => [3,1,1,0,0,3,3,4,0,0,4,1,1,0,0,3,3]

def rear : Bool → Tape
  | false => [3,1,0,3,3,1,4,0,0,4,1,0,3,3]
  | true  => [3,1,0,3,3,1,1,4,0,0,4,1,0,3]

def image (x : Digit) : Tape :=
  if x=0 then [2,2,2,2,1,2] else
  if x=1 then [1] else
  if x=2 then [0] else
  if x=3 then [2,2,1,2,2,2] else [2,2,2,1,2,2]

def expand (w : Tape) := w.flatMap image

def stack (endWord : Tape) : Word → Tape
  | [] => endWord
  | b::w => front b++expand (stack endWord w)++rear b

theorem letter (d : Digit) : Sends inner (image d) inner [d] := by
  apply Reel.sound
  decide +revert +kernel

theorem innerWord (w : Tape) : Sends inner (expand w) inner w := by
  induction w with
  | nil => exact Sends.empty _
  | cons d w ih => exact (letter d).join ih

theorem lead (b : Bool) : Sends (phases b) (front b) inner [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem finalPart (b : Bool) : Sends inner (rear b) ((phases b).tail++[0]) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem pop (endWord : Tape) (b : Bool) (w : Word) :
    Sends (phases b) (stack endWord (b::w)) ((phases b).tail++[0]) (stack endWord w) := by
  have h := ((lead b).join (innerWord (stack endWord w))).join (finalPart b)
  rw [List.nil_append,List.append_nil] at h
  exact h

theorem grow (b x : Bool) :
    Sends (phases b) [numeral x] (phases b) (bank (change b x)) := by
  apply Reel.sound
  cases b <;> cases x <;> decide +kernel

theorem update (b : Bool) (v : Word) :
    Sends (phases b) (bank v) (phases b) (bank (v.flatMap (change b))) := by
  induction v with
  | nil => exact Sends.empty _
  | cons x v ih =>
    rw [List.flatMap_cons,bank,bank,List.map_append]
    exact (grow b x).join ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
