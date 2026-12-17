import Rule30.BobbinHingeRoutes

/-! The changing bit is exactly at a packet boundary. Work with compressed digits on both sides to check the subsequent histories. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear.Counter.Exit (packed unpack)
open Fifo (children birth send)
open Fifo.Exact (sendFast)

def first (a : Bool) := (packed a).take 1889
def center (a : Bool) : Digit := if a then 0 else 4
def right (a : Bool) := (packed a).drop 1890

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem split (a : Bool) :
    (children (first a)).length=8377 ∧ packed a=first a++center a::right a := by
  have v : (packed a).drop 1889=center a::right a := by
    cases a <;> decide +kernel
  rw [Fifo.Gear.rawLength]
  refine ⟨?_,?_⟩
  · cases a <;> decide +kernel
  exact (List.take_append_drop 1889 (packed a)).symm.trans (congrArg (first a++·) v)

def cut (a b : Bool) := (birth (center a)).set 0 b

theorem revised (a b : Bool) :
    frame a b=children (first a)++(cut a b++children (right a)) := by
  obtain ⟨h,e⟩ := split a
  rw [frame,←unpack,e,children,List.flatMap_append,List.flatMap_cons,←children,←children,
    List.set_append_right _ _ (Nat.le_of_eq h),h,Nat.sub_self,
    List.set_append_left _ _ (show 0<(birth (center a)).length by cases a <;> decide)]
  rfl

def compact (a b : Bool) :=
  (sendFast 1 (first a)).ones ++ ((scan 3 (cut a b)).ones ++ (sendFast 3 (right a)).ones)

theorem code (a b : Bool) : (scan 1 (frame a b)).ones=compact a b := by
  have f : (scan 1 (children (first a))).write=3 := by
    rw [Fifo.Gear.Counter.atPhase,(split a).1];rfl
  have y : (scan 3 (cut a b)).write=3 := by cases a <;> cases b <;> rfl
  rw [revised,scan.append,f,scan.append,y,compact,sendFast.eq,sendFast.eq]
  rfl


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
