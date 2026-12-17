import Rule30.BobbinHingeInsert

/-! The same final sweep with exactly its selected position set or cleared produces four distinct cursor histories. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 12000



inductive Case where
  | zero | one | up | down
  deriving DecidableEq

def choose : Bool → Bool → Case
  | false,false => .zero
  | true,true => .one
  | false,true => .up
  | true,false => .down

def prior : Case → Bool
  | .one | .down => true
  | .zero | .up => false

def selected : Case → Bool
  | .one | .up => true
  | .zero | .down => false

def outlet : Case → Tape
  | .zero => [1,1,3,4,3,0,2,1]
  | .one => [2,2,1,2,0,1,4,3]
  | .up => [2,1,1,2,1,4,2,3]
  | .down => [1,3,4,3,4,2]

def inlet : Case → Tape
  | .zero => [4,1,1,3,4,3,0,2]
  | .one => [4,2,2,1,2,0,1,4]
  | .up => [4,2,1,1,2,1,4,2]
  | .down => [4,1,3,4,3,4]

def last : Case → Digit
  | .zero => 1
  | .one | .up => 3
  | .down => 2

def frame (a b : Bool) := (cell 0 false (a,true)).set 8377 b
def digits (z : Case) := (scan 1 (frame (prior z) (selected z))).ones
def left (z : Case) := below (digits z) (inlet z)

theorem equals (a b : Bool) :
    (scan 1 (frame a b)).ones=digits (choose a b) := by cases a <;> cases b <;> rw [choose,digits,prior,selected]

theorem unchanged (a : Bool) : frame a a=cell 0 false (a,true) := by
  have e := (Fifo.Gear.Counter.point (Fifo.Gear.Counter.checked 0 (a,true)).2.1 [] []).1
  have f : Fifo.Gear.Counter.page 0 ([]++[(a,true)])=cell 0 false (a,true)++Fifo.Gear.trailer 0 := by
    simp [Fifo.Gear.Counter.page,Fifo.Gear.Counter.body]
  have l : 8377<(cell 0 false (a,true)).length := by rw [Fifo.Gear.Counter.cellLength];decide
  rw [f,show Fifo.Gear.Counter.work []+Fifo.Gear.Counter.high 0=8377 from rfl,
    List.getElem?_append_left l,show Fifo.Gear.Counter.data 0 (a,true)=(a,false) by cases a <;> rfl,
    List.getElem?_eq_getElem l] at e
  unfold frame
  exact (congrArg ((cell 0 false (a,true)).set 8377) (Option.some.inj e).symm).trans
    (List.set_getElem_self l)


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
