import Rule30.CouplerCrownResult

/-! Prefix a Bobbin comparison with an arbitrary label. Each
label bit controls a distinct tile of twenty records. After two
sweeps the tile has become sixty symbols. Ten of their reads
append single zeros to the rear of the queue. -/
namespace Rule30.Coupler.Corridor.Trail
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (phase scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)

def tile (b : Bool) : Word :=
  List.replicate (if b then 6 else 1) false++List.replicate 10 true++
  List.replicate (if b then 4 else 9) false
def lead (w : Word) := w.flatMap tile
def tail (a b : Bool) : Word := [a,b,a,a,a,true]
def records (w : Word) (a b : Bool) := lead w++tail a b
def input (w : Word) (a b : Bool) := load (records w a b)
def atStep (w : Word) (a b : Bool) (i : Nat) := tape (records w a b) i
def padding (n : Nat) : Word := List.replicate (10*n) false
def date (n : Nat) := 260*n+67
def expires (w : Word) (a b : Bool) := ∃ t,atStep w a b t=[]

variable (w : Word) (a b : Bool)

theorem tileShape :
    (tile b).length=20 ∧ (printed (tile b)).length=60 ∧
    (scan 1 (printed (tile b))).write=1 ∧
    children (scan 1 (printed (tile b))).ones=List.replicate 10 false := by
  cases b <;> decide +kernel

theorem width : (lead w).length=20*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [lead,List.flatMap_cons,List.length_append,←lead,ih,(tileShape c).1,List.length_cons]
    omega

theorem field : (printed (lead w)).length=60*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [lead,List.flatMap_cons,←lead,printed,List.flatMap_append,List.length_append,
      ←printed,←printed,ih,(tileShape c).2.1,List.length_cons]
    omega

theorem emits :
    children (scan 1 (printed (lead w))).ones=padding w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have z := (tileShape c).2.2
    rw [lead,List.flatMap_cons,←lead,printed,List.flatMap_append,←printed,←printed,
      scan.append,z.1,ForwardLoom.Bobbin.Fifo.pre,children,List.flatMap_append,
      ←children,←children,z.2,ih,padding,padding,List.length_cons,
      show 10*(w.length+1)=10*w.length+10 by omega]
    rfl

theorem copied : atStep w a b (200*w.length+61)=printed (lead w)++printed (tail a b) := by
  have z : (records w a b).length=20*w.length+6 := by
    rw [records,List.length_append,width];rfl
  have e := printedAt (records w a b)
  rw [z,show 10*(20*w.length+6)+1=200*w.length+61 by omega] at e
  exact e.trans (List.flatMap_append ..)

theorem before : atStep w a b (260*w.length+61)=printed (tail a b)++padding w.length := by
  have z := sweep (w:=input w a b) (t:=200*w.length+61) (copied w a b)
  rw [field,show 200*w.length+61+60*w.length=260*w.length+61 by omega,
    show ForwardLoom.Bobbin.Fifo.phase (200*w.length+61)=1 by apply Fin.ext;change (200*w.length+61)%5=1;omega,
    emits] at z
  exact z

end Rule30.Coupler.Corridor.Trail
