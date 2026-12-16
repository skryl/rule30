import Rule30.TrackChimePulseResult
import Rule30.FlareBeamShield

/-! An eleven-tick clock immediately to the west of the unchanged
eight-phase data. Eight fixed cells protect it from the east. -/
namespace Rule30.TrackChime.Short
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue
open Flare (Base)
open Flare.Beam (Lock)
open Center.Reverse (word crop)
set_option Elab.async false
set_option maxHeartbeats 1600000

def install (y : Row) : Row := fun j =>
  if j<0 then Flare.bit (18+j)
  else if j<8 then (176:Nat).testBit j.toNat else y (j-8)

def row (P w : Word) := install (TrackUniform.row P w)

theorem plate (y : Row) : Lock (install y) 2 0 := by
  change Flare.Band (install y) 0 18 9 (Flare.shield 0)
  constructor
  · intro i l
    rw [install,if_pos l,Int.sub_zero]
  let x := install y
  have r : word x 8 1=(y 0).toNat := by
    rw [word,word,Nat.mul_zero,Nat.add_zero]
    rfl
  have v : word x 0 9=176+256*(y 0).toNat := by
    have h : word x 0 9=176+256*(word x 8 1) := by
      rw [word,word,word,word,word,word,word,word]
      change 0+2*(0+2*(0+2*(0+2*(1+2*(1+2*(0+2*(1+2*(word x 8 1))))))))=_
      omega
    rw [h,r]
  change (Flare.shield 0).testBit (word x 0 9)=true
  rw [v]
  cases y 0 <;> decide

theorem west (y : Row) (t : Nat) (i : Int) (l : i<0) :
    run (install y) t i=Flare.bit (18+i+39*↑t) := by
  have h := ((plate y).keep (by decide) t).1 i (by omega)
  rw [h]
  apply Flare.same
  omega

theorem data (y : Row) (i : Int) (b : 8≤i) : install y i=y (i-8) := by
  rw [install,if_neg (by omega),if_neg (by omega)]

theorem returns (P w : Word) :
    ∀i≥(8:Int),Ruler.frame (row P w) (TrackUniform.gate P w).P i=row P w i := by
  intro i l
  have h : ∀j≥(8:Int),row P w j=HiddenTile.Fir.view (TrackUniform.row P w) (-8) j := by
    intro j b
    rw [row,data _ _ b,HiddenTile.Fir.view]
    congr 1;omega
  rw [Ruler.same h _ _ l,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    row,data _ _ l,←Cycle.source P w (i-8) (by omega),Ruler.frame]
  congr 1;omega

end Rule30.TrackChime.Short
