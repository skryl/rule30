import Rule30.GridRevisitPhaseForkWakeSubtractSingle
import Rule30.LampStopBorrowRoute

/-!
Arbitrary finite diagonal tape starts with the incoming command as
its control. All times in one progression use the same operand strip.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Route
open Ruler (frame)
open LampStop
open HiddenTile.Relay (put)
open Diagonal (Digit)
open Diagonal.Packets (readAt)

def ray : Int := -57928
def index (a m : Nat) (v : List Digit) := a+2^(2*v.length)*m
def source (a m : Nat) (v : List Digit) (c : Bool) :=
  First.pad.command a (2*v.length) (digits v) (index a m v) c
def idle (a : Nat) (v : List Digit) (c : Bool) :=
  First.pad.idle a (2*v.length) (digits v) c
def date (a m : Nat) (v : List Digit) := 55332+36720*index a m v
def contact (a m : Nat) (v : List Digit) (c : Bool) :=
  frame (source a m v c) (date a m v)

theorem ready (a m : Nat) (v : List Digit) (c : Bool) :
    Borrow.Port (contact a m v c) ray c v := by
  have dt : date a m v=First.pad.date (First.pad.index a (2*v.length) m) := by
    simp only [date,Pad.date,Pad.index,First.pad,Loop.due,index,Nat.zero_add]
    omega
  obtain ⟨h,z⟩ := First.pad.ready First.valid a (2*v.length) m (digits v) c
  rw [contact,dt,source,show index a m v=First.pad.index a (2*v.length) m by
    simp only [index,Pad.index,First.pad,Nat.zero_add]]
  refine ⟨operand z (Nat.le_refl _),?_⟩
  have r := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at r
  rw [readAt,run,Int.natCast_zero,Int.sub_zero,show ray+1-1=ray by omega]
  exact Prod.ext (r.trans (by cases c <;> decide +kernel))
    ((h 1 (by decide)).trans (by cases c <;> decide +kernel))

theorem release (a m : Nat) (v : List Digit) (c : Bool) :
    let i := query 0 (4*index a m v)
    idle a v c i=true ∧ put (idle a v c) i false=source a m v c :=
  First.pad.release a (2*v.length) _ (digits v) c

theorem fixed (a m r : Nat) (v : List Digit) (c d : Bool) (i : Int) (l : i<ray) :
    source a m v c i=source a r v d i := by
  change i<Loop.port at l
  simp only [source,Pad.command,Pad.pack,if_pos l]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Route
