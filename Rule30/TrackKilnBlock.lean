import Rule30.DoubleRelayBobbinTrackFiring
import Rule30.Wire

/-!
A Rule 30 cell block for the first two generations of the eight-rule
compiler. Only the raw eight-bit X letter is variable. The complete
twelve-bit Y record written at tick 17 supplies the data for a second
gate, which retains or erases the record according to its slot.
-/
namespace Rule30.TrackKiln
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Plan Planes
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def bits (s : String) := s.toList.map (· == '1')
def X := Weave.letter
def Y (a : Bool) : Word := Track.Shape.bit a ++ [false,false,false,false]
def blank : Word := List.replicate 8 false
def output (keep a : Bool) := if keep then X a else blank

def apron (keep : Bool) := if keep then
  bits "11001010100101100101110110111111000000000110"
  else bits "00101000011000000001110110111111000000000110"
def lead (keep : Bool) := if keep then bits "001111110101000100"
  else bits "000011101100001011"

def raw (keep a : Bool) := apron keep ++ X a ++ bits "0000010000000000"
def gate (keep a : Bool) := lead keep ++ Y a ++ bits "0000"

theorem widths (q a : Bool) :
    (raw q a).length=68 ∧ (gate q a).length=34 ∧ (X a).length=8 ∧ (Y a).length=12 := by
  decide +revert +kernel

theorem cones (q a : Bool) :
    Wire.evolve (raw q a) 17=gate q a ∧ Wire.evolve (gate q a) 13=output q a := by
  decide +revert +kernel

variable {x : Row} {j : Int} {q a : Bool}

theorem write (h : slice x j 68=raw q a) :
    slice (run x 17) (j+17) 34=gate q a := by
  have e := (cones q a).1
  rw [←h,show 68=34+2*17 by rfl,Wire.evolve_slice] at e
  exact e

theorem consume (h : slice x j 34=gate q a) :
    slice (run x 13) (j+13) 8=output q a := by
  have e := (cones q a).2
  rw [←h,show 34=8+2*13 by rfl,Wire.evolve_slice] at e
  exact e

theorem input (h : slice x j 68=raw q a) : slice x (j+44) 8=X a := by
  have e : ((raw q a).drop 44).take 8=X a := by cases a <;> cases q <;> decide +kernel
  rw [←h,show 68=44+24 by rfl,Wire.slice_add,List.drop_left' (by simp),
    Wire.slice_take _ _ (by decide)] at e
  exact e

theorem generated (h : slice x j 34=gate q a) : slice x (j+18) 12=Y a := by
  have e : ((gate q a).drop 18).take 12=Y a := by cases a <;> cases q <;> decide +kernel
  rw [←h,show 34=18+16 by rfl,Wire.slice_add,List.drop_left' (by simp),
    Wire.slice_take _ _ (by decide)] at e
  exact e

theorem ordinary (h : slice x j 68=raw q a) :
    slice x (j+44) 8=X a ∧ slice (run x 17) (j+35) 12=Y a ∧
      slice (run x 30) (j+30) 8=output q a := by
  have z := write h
  have f := consume z
  rw [←run_add,show j+17+13=j+30 by omega] at f
  exact ⟨input h,by rw [show j+35=j+17+18 by omega];exact generated z,f⟩

end Rule30.TrackKiln
